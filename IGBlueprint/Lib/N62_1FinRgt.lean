import IGBlueprint.Lib.N62_1FinVal

/-!
# Node 62.1: the whole eastern flank

`left_long`: after a last minimum of the clock the whole flank up to the right corner is read on the left bank. `value_right`: the
corrected mean tends to `-λ + j P` at every real point of an interval `(a', r)`, where `j` is the terminal index.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times Loc)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_frm)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r a s₁ : ℝ} {τ : ℝ → ℝ} {k θ : ℝ} {Λ : ℂ × ℂ → ℝ} {S : Set ℂ} {m : ℂ → ℝ}

/-- **The frame on the left bank** on the whole flank after a last minimum of the clock. -/
theorem left_long {B : PlaneRay → ℝ → Prop} (hr : Lnd z γ x)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ B e q)
    (h : Crn F z γ x l r) (hC : Clock F z γ r a s₁ τ) {t₀ b₀ : ℝ} (h0' : t₀ ∈ Ioo a r) (hmin : ∀ t ∈ Ioo t₀ r, τ t₀ < τ t)
    (hb : b₀ ∈ Ioo t₀ r) :
    ∃ (q : ℚ) (e : PlaneRay) (gL ζ : ℂ → ℂ) (Z T : ℝ → ℝ), Fine e ∧ Reads hWin z γ e q ∧ B e q ∧
      Frm F z e q t₀ b₀ gL ζ Z ∧ Times e q T ∧ (∀ t ∈ Ioo t₀ b₀, Z t ∈ Lb e q) ∧ ∀ t ∈ Ioo t₀ b₀, τ t = T (Z t) := by
  obtain ⟨a₁, ha₁⟩ := exists_between h0'.1
  obtain ⟨b₁, hb₁⟩ := exists_between hb.2
  have hIcc : Icc a₁ b₁ ⊆ Ioo a r := fun t ht => ⟨ha₁.1.trans_le ht.1, ht.2.trans_lt hb₁.2⟩
  have hab : a₁ ≤ b₁ := (ha₁.2.trans (hb.1.trans hb₁.1)).le
  -- a rational time after all times of the piece
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hC.cont.mono hIcc)
  obtain ⟨q, hq, hq1, -⟩ := hr.exists_rat (hC.mem t₂ (hIcc ht₂)).1 (hC.mem t₂ (hIcc ht₂)).1
  have hτq : ∀ t ∈ Ioo a₁ b₁, τ t < q := fun t ht => (hmax (Ioo_subset_Icc_self ht)).trans_lt hq1
  have hsub : ∀ t ∈ Ioo a₁ b₁, t ∈ Ioo a r := fun t ht => hIcc (Ioo_subset_Icc_self ht)
  obtain ⟨e, he, hR, hB⟩ := hpl q hq
  obtain ⟨gL, ζ, Z, hf⟩ := exists_frm h.near he (h.off_trace hr he hR) (a := a₁) (b := b₁) fun t ht =>
    (hr.trace_iff he hR le_rfl).2 (Or.inr ⟨τ t, (hτq t ht).le, hC.val t (hsub t ht)⟩)
  have h01 : t₀ ∈ Ioo a₁ b₁ := ⟨ha₁.2, hb.1.trans hb₁.1⟩
  -- the sheet
  obtain ⟨m, δ, hδ, hsh⟩ := exists_sheet (Z t₀ + e.U q) (e.X q)
  have hev : ∀ᶠ t in 𝓝 t₀, Z t < Z t₀ + δ :=
    (hf.edge.cont.continuousAt (isOpen_Ioo.mem_nhds h01)).eventually (gt_mem_nhds (by linarith))
  obtain ⟨c₃, c₄, h4, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hf' := (hf.shift m).sub (a' := t₀) (b' := b₀) fun t ht => ⟨ha₁.2.trans ht.1, ht.2.trans hb₁.1⟩
  set Z' : ℝ → ℝ := fun t => Z t + 2 * π * m with hZ'
  have hin : ∀ t ∈ Ioo t₀ b₀, t ∈ Ioo a₁ b₁ := fun t ht => ⟨ha₁.2.trans ht.1, ht.2.trans hb₁.1⟩
  -- the tip is not met
  have htip : ∀ t ∈ Ioo t₀ b₀, Z' t + e.U q ≠ 0 := fun t ht h8 => by
    have h9 : Z' t = -e.U q := by linarith
    have h10 := hf'.value he ht (by rw [h9]; exact vis_tip he.gen he.ne q)
    rw [h9, Psi_tip, he.exp] at h10
    have h12 := hC.uni t (hsub t (hin t ht)) q hq (by rw [hr.pos_plane he hR le_rfl, ← h10]; ring)
    exact (hτq t (hin t ht)).ne' h12
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hτ : ∀ t ∈ Ioo t₀ b₀, Z' t ∈ Rb e q ∪ Lb e q → τ t = T (Z' t) := fun t ht hm => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ hm
    have h8 := hf'.value he ht m1
    rw [m2, he.exp] at h8
    refine (hC.uni t (hsub t (hin t ht)) _ (hR.low (k := 0) (θ := 0) m3) ?_).symm
    rw [hr.pos_plane he hR m3, ← h8]; ring
  have hcont : ContinuousOn Z' (Ioo t₀ b₀) := hf'.edge.cont
  -- a first piece
  set b₂ := min b₀ c₄ with hb₂
  have h6 : t₀ < b₂ := lt_min hb.1 h4.2
  have hb₂' : ∀ t ∈ Ioo t₀ b₂, t ∈ Ioo t₀ b₀ := fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hside : ∀ t ∈ Ioo t₀ b₂, Z' t ∈ Rb e q ∨ Z' t ∈ Lb e q := fun t ht => by
    have a2 : Z t < Z t₀ + δ := h5 ⟨h4.1.trans ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have a3 := hf.edge.mono h01 (hin t (hb₂' t ht)) ht.1
    have a4 := hsh (Z t + e.U q) ⟨by linarith, by linarith⟩
    have h8 : Z' t + e.U q ∈ Ioo (-e.X q) (2 * π - e.X q) := by constructor <;> simp only [hZ'] <;> linarith [a4.1, a4.2]
    rcases lt_or_gt_of_ne (htip t (hb₂' t ht)) with h9 | h9
    · exact Or.inr ⟨h8.1, h9⟩
    · exact Or.inl ⟨h9, h8.2⟩
  have hivt : ∀ u ∈ Ioo t₀ b₀, ∀ t ∈ Ioo t₀ b₀, u ≤ t → Z' u + e.U q < 0 → Z' t + e.U q < 0 := fun u hu t ht hut hLb => by
    by_contra hcon
    have h9 : ContinuousOn (fun u => Z' u + e.U q) (Icc u t) :=
      (hcont.mono fun v hv => ⟨hu.1.trans_le hv.1, hv.2.trans_lt ht.2⟩).add continuousOn_const
    obtain ⟨v, hv, h10⟩ := intermediate_value_Icc hut h9 (show (0 : ℝ) ∈ Icc _ _ from ⟨hLb.le, not_lt.1 hcon⟩)
    exact htip v ⟨hu.1.trans_le hv.1, hv.2.trans_lt ht.2⟩ h10
  -- the first piece lies on the left bank
  have hleft : ∀ t ∈ Ioo t₀ b₂, Z' t ∈ Lb e q := fun t ht => by
    refine (hside t ht).resolve_left fun hRb => ?_
    have h8 : ∀ u ∈ Ioo t₀ t, Z' u ∈ Rb e q := fun u hu => by
      have hu' : u ∈ Ioo t₀ b₂ := ⟨hu.1, hu.2.trans ht.2⟩
      refine (hside u hu').resolve_right fun hLb => ?_
      exact absurd (hivt u (hb₂' u hu') t (hb₂' t ht) hu.2.le hLb.2) (not_lt.2 hRb.1.le)
    have h9 : ∀ u ∈ Ioo t₀ t, τ t < τ u := fun u hu => by
      have hu' : u ∈ Ioo t₀ b₂ := ⟨hu.1, hu.2.trans ht.2⟩
      rw [hτ u (hb₂' u hu') (Or.inl (h8 u hu)), hτ t (hb₂' t ht) (Or.inl hRb)]
      exact hT2 (h8 u hu) hRb (hf'.edge.mono (hb₂' u hu') (hb₂' t ht) hu.2)
    have h10 : Tendsto τ (𝓝[>] t₀) (𝓝 (τ t₀)) := (hC.cont.continuousAt (isOpen_Ioo.mem_nhds h0')).tendsto.mono_left nhdsWithin_le_nhds
    have h11 : τ t ≤ τ t₀ := ge_of_tendsto h10 (by filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu using (h9 u hu).le)
    exact absurd (hmin t ⟨ht.1, (hb₂' t ht).2.trans hb.2⟩) (not_lt.2 h11)
  have hall : ∀ t ∈ Ioo t₀ b₀, Z' t ∈ Lb e q := fun t ht => by
    obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min h6 ht.1)
    have hu : u ∈ Ioo t₀ b₂ := ⟨hu1, hu2.trans_le (min_le_left _ _)⟩
    have hut : u < t := hu2.trans_le (min_le_right _ _)
    have h7 := hleft u hu
    have h8 := hf'.edge.mono (hb₂' u hu) ht hut
    exact ⟨by linarith [h7.1], hivt u (hb₂' u hu) t ht hut.le h7.2⟩
  exact ⟨q, e, _, _, Z', T, he, hR, hB, hf', ⟨hT1, hT2, hT3⟩, hall, fun t ht => hτ t ht (Or.inr (hall t ht))⟩

/-- **The mean on the whole eastern flank.** -/
theorem value_right (hk : flowing k) (hr : Lnd z γ x)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ Bnk k θ z S m e q)
    (h : Crn F z γ x l r) (hS : MapsTo F QH S) (hΛ : SecArg F Λ) {j : ℤ} (hj : (Passage.ray hWin z γ k θ).terminalIndex x j) :
    ∃ a' < r, ∀ t ∈ Ioo a' r,
      Tendsto (fun y => m (F y) + θ * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ)) (𝓝 (-lam k + j * (2 * π * chi k))) := by
  have hP := hr.path
  have hpl' : Pl z γ := fun q hq => by obtain ⟨e, he, hR, -⟩ := hpl q hq; exact ⟨e, he, hR⟩
  obtain ⟨s₀, hs₀, hlog⟩ := hr.log_close
  obtain ⟨s₂, hs₂, hj2⟩ := (mem_late hP.ne).1 (show _ ∈ late (Alive (around hWin z) γ) from hj.2)
  have hs1 : max s₀ s₂ ∈ Alive (around hWin z) γ := by rcases max_choice s₀ s₂ with h | h <;> rw [h] <;> assumption
  obtain ⟨a, τ, -, hla, hC⟩ := exists_clock hr hpl' h h.lt hs1
  obtain ⟨c, hc⟩ := exists_between hC.lt
  obtain ⟨t₀, h0, hmin⟩ := hC.last hr hc
  have h0' : t₀ ∈ Ioo a r := ⟨hc.1.trans_le h0.1, h0.2⟩
  have hmono : ∀ t ∈ Ioo t₀ r, ∀ t' ∈ Ioo t r, τ t < τ t' := fun t ht t' ht' => by
    obtain ⟨b₀, hb₀⟩ := exists_between ht'.2
    obtain ⟨q, e, gL, ζ, Z, T, -, -, -, hf, hT, hL, hτ⟩ := left_long hr hpl h hC h0' hmin (b₀ := b₀) ⟨ht.1.trans (ht'.1.trans hb₀.1), hb₀.2⟩
    have m1 : t ∈ Ioo t₀ b₀ := ⟨ht.1, ht'.1.trans hb₀.1⟩
    have m2 : t' ∈ Ioo t₀ b₀ := ⟨ht.1.trans ht'.1, hb₀.1⟩
    rw [hτ t m1, hτ t' m2]
    exact hT.mono (hL t m1) (hL t' m2) (hf.edge.mono m1 m2 ht'.1)
  refine ⟨t₀, h0.2, fun t ht => ?_⟩
  obtain ⟨b₀, hb₀⟩ := exists_between ht.2
  obtain ⟨q, e, gL, ζ, Z, T, he, hR, hB, hf, hT, hL, hτ⟩ := left_long hr hpl h hC h0' hmin (b₀ := b₀) ⟨ht.1.trans hb₀.1, hb₀.2⟩
  have har : ∀ s ∈ Ioo t₀ b₀, s ∈ Ioo a r := fun s hs => ⟨h0'.1.trans hs.1, hs.2.trans hb₀.2⟩
  have har0 : ∀ s ∈ Ioo t₀ b₀, s ∈ Ioo t₀ r := fun s hs => ⟨hs.1, hs.2.trans hb₀.2⟩
  have ht' : t ∈ Ioo t₀ b₀ := ⟨ht.1, hb₀.1⟩
  have hinj : InjOn (fun t : ℝ => F t) (Ioo t₀ b₀) := by
    have h2 : ∀ s ∈ Ioo t₀ b₀, ∀ s' ∈ Ioo t₀ b₀, s < s' → F s ≠ F s' := fun s hs s' hs' hlt h0 => by
      have h3 := hmono s (har0 s hs) s' ⟨hlt, (har0 s' hs').2⟩
      exact h3.ne (hC.uni s' (har s' hs') _ (hC.mem s (har s hs)).1 (by rw [← hC.val s (har s hs), h0]))
    intro s hs s' hs' h0
    rcases lt_trichotomy s s' with h3 | h3 | h3
    · exact absurd h0 (h2 s hs s' hs' h3)
    · exact h3
    · exact absurd h0.symm (h2 s' hs' s hs h3)
  have m1 := hC.mem t (har t ht')
  have m2 := hj2 ⟨m1.1, (le_max_right _ _).trans_lt m1.2⟩
  have key := value_at (d := .left) (N := -j) hk hr he hR hB h hS hΛ hf hT hL (fun s hs => ⟨hτ s hs, hC.val s (har s hs)⟩) hinj ht'
    fun n v hv hlt hn => by
      refine corner_index (k := k) (θ := θ) hr h hΛ hC (har t ht') ⟨s₀, (le_max_left _ _).trans_lt m1.2, hlog⟩ ?_ (hmono t ht)
        (v := v) ⟨hlt, (har0 v hv).2⟩ ?_
      · have := m2.2
        rwa [N43_1Fin.ray_pos_eq hr.fine m1.1] at this
      · rw [hn]; show _ - (0 : ℝ) + _ = _; ring
  have e1 : Side.left.select (-lam k) (lam k) - ((-j : ℤ) : ℝ) * (2 * π * chi k) = -lam k + j * (2 * π * chi k) := by
    show -lam k - _ = _; push_cast; ring
  rwa [e1] at key

end IGBlueprint.Lib.N62_1Fin
