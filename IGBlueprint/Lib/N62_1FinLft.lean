import IGBlueprint.Lib.N62_1FinLfc

/-!
# Node 62.1: the whole western flank

The mirror image of `N62_1FinRgt`. `right_long`: before a first minimum of the clock the whole flank from the left corner is read on the
right bank. `value_left`: the corrected mean tends to `λ - P + j P` at every real point of an interval `(l, b')`.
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

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r b s₁ : ℝ} {τ : ℝ → ℝ} {k θ : ℝ} {Λ : ℂ × ℂ → ℝ} {S : Set ℂ} {m : ℂ → ℝ}

/-- The angles just to the left of a given one lie strictly between two starts, after a shift by periods. -/
theorem exists_sheetL (y X : ℝ) : ∃ (m : ℤ) (δ : ℝ), 0 < δ ∧ ∀ u ∈ Ioo (y - δ) y, u + 2 * π * m ∈ Ioo (-X) (2 * π - X) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h1 := sub_toIocDiv_zsmul_mem_Ioc hpi (-X) y
  set j := toIocDiv hpi (-X) y
  rw [zsmul_eq_mul] at h1
  refine ⟨-j, y - j * (2 * π) + X, by linarith [h1.1], fun u hu => ?_⟩
  push_cast
  constructor <;> linarith [h1.1, h1.2, hu.1, hu.2]

/-- **The frame on the right bank** on the whole flank before a first minimum of the clock. -/
theorem right_long {B : PlaneRay → ℝ → Prop} (hr : Lnd z γ x)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ B e q)
    (h : Crn F z γ x l r) (hC : ClockL F z γ l b s₁ τ) {t₀ a₀ : ℝ} (h0' : t₀ ∈ Ioo l b) (hmin : ∀ t ∈ Ioo l t₀, τ t₀ < τ t)
    (ha : a₀ ∈ Ioo l t₀) :
    ∃ (q : ℚ) (e : PlaneRay) (gL ζ : ℂ → ℂ) (Z T : ℝ → ℝ), Fine e ∧ Reads hWin z γ e q ∧ B e q ∧
      Frm F z e q a₀ t₀ gL ζ Z ∧ Times e q T ∧ (∀ t ∈ Ioo a₀ t₀, Z t ∈ Rb e q) ∧ ∀ t ∈ Ioo a₀ t₀, τ t = T (Z t) := by
  obtain ⟨a₁, ha₁⟩ := exists_between ha.1
  obtain ⟨b₁, hb₁⟩ := exists_between h0'.2
  have hIcc : Icc a₁ b₁ ⊆ Ioo l b := fun t ht => ⟨ha₁.1.trans_le ht.1, ht.2.trans_lt hb₁.2⟩
  have hab : a₁ ≤ b₁ := (ha₁.2.trans (ha.2.trans hb₁.1)).le
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hC.cont.mono hIcc)
  obtain ⟨q, hq, hq1, -⟩ := hr.exists_rat (hC.mem t₂ (hIcc ht₂)).1 (hC.mem t₂ (hIcc ht₂)).1
  have hτq : ∀ t ∈ Ioo a₁ b₁, τ t < q := fun t ht => (hmax (Ioo_subset_Icc_self ht)).trans_lt hq1
  have hsub : ∀ t ∈ Ioo a₁ b₁, t ∈ Ioo l b := fun t ht => hIcc (Ioo_subset_Icc_self ht)
  obtain ⟨e, he, hR, hB⟩ := hpl q hq
  obtain ⟨gL, ζ, Z, hf⟩ := exists_frm h.near he (h.off_trace hr he hR) (a := a₁) (b := b₁) fun t ht =>
    (hr.trace_iff he hR le_rfl).2 (Or.inr ⟨τ t, (hτq t ht).le, hC.val t (hsub t ht)⟩)
  have h01 : t₀ ∈ Ioo a₁ b₁ := ⟨ha₁.2.trans ha.2, hb₁.1⟩
  -- the sheet
  obtain ⟨m, δ, hδ, hsh⟩ := exists_sheetL (Z t₀ + e.U q) (e.X q)
  have hev : ∀ᶠ t in 𝓝 t₀, Z t₀ - δ < Z t :=
    (hf.edge.cont.continuousAt (isOpen_Ioo.mem_nhds h01)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨c₃, c₄, h4, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hf' := (hf.shift m).sub (a' := a₀) (b' := t₀) fun t ht => ⟨ha₁.2.trans ht.1, ht.2.trans hb₁.1⟩
  set Z' : ℝ → ℝ := fun t => Z t + 2 * π * m with hZ'
  have hin : ∀ t ∈ Ioo a₀ t₀, t ∈ Ioo a₁ b₁ := fun t ht => ⟨ha₁.2.trans ht.1, ht.2.trans hb₁.1⟩
  -- the tip is not met
  have htip : ∀ t ∈ Ioo a₀ t₀, Z' t + e.U q ≠ 0 := fun t ht h8 => by
    have h9 : Z' t = -e.U q := by linarith
    have h10 := hf'.value he ht (by rw [h9]; exact vis_tip he.gen he.ne q)
    rw [h9, Psi_tip, he.exp] at h10
    have h12 := hC.uni t (hsub t (hin t ht)) q hq (by rw [hr.pos_plane he hR le_rfl, ← h10]; ring)
    exact (hτq t (hin t ht)).ne' h12
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hτ : ∀ t ∈ Ioo a₀ t₀, Z' t ∈ Rb e q ∪ Lb e q → τ t = T (Z' t) := fun t ht hm => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ hm
    have h8 := hf'.value he ht m1
    rw [m2, he.exp] at h8
    refine (hC.uni t (hsub t (hin t ht)) _ (hR.low (k := 0) (θ := 0) m3) ?_).symm
    rw [hr.pos_plane he hR m3, ← h8]; ring
  have hcont : ContinuousOn Z' (Ioo a₀ t₀) := hf'.edge.cont
  -- a first piece
  set a₂ := max a₀ c₃ with ha₂
  have h6 : a₂ < t₀ := max_lt ha.2 h4.1
  have ha₂' : ∀ t ∈ Ioo a₂ t₀, t ∈ Ioo a₀ t₀ := fun t ht => ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have hside : ∀ t ∈ Ioo a₂ t₀, Z' t ∈ Rb e q ∨ Z' t ∈ Lb e q := fun t ht => by
    have a2 : Z t₀ - δ < Z t := h5 ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans h4.2⟩
    have a3 := hf.edge.mono (hin t (ha₂' t ht)) h01 ht.2
    have a4 := hsh (Z t + e.U q) ⟨by linarith, by linarith⟩
    have h8 : Z' t + e.U q ∈ Ioo (-e.X q) (2 * π - e.X q) := by constructor <;> simp only [hZ'] <;> linarith [a4.1, a4.2]
    rcases lt_or_gt_of_ne (htip t (ha₂' t ht)) with h9 | h9
    · exact Or.inr ⟨h8.1, h9⟩
    · exact Or.inl ⟨h9, h8.2⟩
  have hivt : ∀ u ∈ Ioo a₀ t₀, ∀ t ∈ Ioo a₀ t₀, u ≤ t → 0 < Z' t + e.U q → 0 < Z' u + e.U q := fun u hu t ht hut hRb => by
    by_contra hcon
    have h9 : ContinuousOn (fun u => Z' u + e.U q) (Icc u t) :=
      (hcont.mono fun v hv => ⟨hu.1.trans_le hv.1, hv.2.trans_lt ht.2⟩).add continuousOn_const
    obtain ⟨v, hv, h10⟩ := intermediate_value_Icc hut h9 (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon, hRb.le⟩)
    exact htip v ⟨hu.1.trans_le hv.1, hv.2.trans_lt ht.2⟩ h10
  -- the first piece lies on the right bank
  have hright : ∀ t ∈ Ioo a₂ t₀, Z' t ∈ Rb e q := fun t ht => by
    refine (hside t ht).resolve_right fun hLb => ?_
    have h8 : ∀ u ∈ Ioo t t₀, Z' u ∈ Lb e q := fun u hu => by
      have hu' : u ∈ Ioo a₂ t₀ := ⟨ht.1.trans hu.1, hu.2⟩
      refine (hside u hu').resolve_left fun hRb => ?_
      exact absurd (hivt t (ha₂' t ht) u (ha₂' u hu') hu.1.le hRb.1) (not_lt.2 hLb.2.le)
    have h9 : ∀ u ∈ Ioo t t₀, τ t < τ u := fun u hu => by
      have hu' : u ∈ Ioo a₂ t₀ := ⟨ht.1.trans hu.1, hu.2⟩
      rw [hτ u (ha₂' u hu') (Or.inr (h8 u hu)), hτ t (ha₂' t ht) (Or.inr hLb)]
      exact hT3 hLb (h8 u hu) (hf'.edge.mono (ha₂' t ht) (ha₂' u hu') hu.1)
    have h10 : Tendsto τ (𝓝[<] t₀) (𝓝 (τ t₀)) := (hC.cont.continuousAt (isOpen_Ioo.mem_nhds h0')).tendsto.mono_left nhdsWithin_le_nhds
    have h11 : τ t ≤ τ t₀ := ge_of_tendsto h10 (by filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu using (h9 u hu).le)
    exact absurd (hmin t ⟨ha.1.trans (ha₂' t ht).1, ht.2⟩) (not_lt.2 h11)
  have hall : ∀ t ∈ Ioo a₀ t₀, Z' t ∈ Rb e q := fun t ht => by
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt h6 ht.2)
    have hu : u ∈ Ioo a₂ t₀ := ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
    have hut : t < u := (le_max_right _ _).trans_lt hu1
    have h7 := hright u hu
    have h8 := hf'.edge.mono ht (ha₂' u hu) hut
    exact ⟨hivt t ht u (ha₂' u hu) hut.le h7.1, by linarith [h7.2]⟩
  exact ⟨q, e, _, _, Z', T, he, hR, hB, hf', ⟨hT1, hT2, hT3⟩, hall, fun t ht => hτ t ht (Or.inl (hall t ht))⟩

/-- **The mean on the whole western flank.** -/
theorem value_left (hk : flowing k) (hr : Lnd z γ x)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ Bnk k θ z S m e q)
    (h : Crn F z γ x l r) (hl : F l = x) (hS : MapsTo F QH S) (hΛ : SecArg F Λ) {j : ℤ}
    (hj : (Passage.ray hWin z γ k θ).terminalIndex x j) :
    ∃ b' > l, ∀ t ∈ Ioo l b',
      Tendsto (fun y => m (F y) + θ * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ))
        (𝓝 (lam k - 2 * π * chi k + j * (2 * π * chi k))) := by
  have hP := hr.path
  have hpl' : Pl z γ := fun q hq => by obtain ⟨e, he, hR, -⟩ := hpl q hq; exact ⟨e, he, hR⟩
  obtain ⟨s₀, hs₀, hlog⟩ := hr.log_close
  obtain ⟨s₂, hs₂, hj2⟩ := (mem_late hP.ne).1 (show _ ∈ late (Alive (around hWin z) γ) from hj.2)
  have hs1 : max s₀ s₂ ∈ Alive (around hWin z) γ := by rcases max_choice s₀ s₂ with h | h <;> rw [h] <;> assumption
  obtain ⟨b, τ, -, hC⟩ := exists_clockL hr hpl' h hl hs1
  obtain ⟨c, hc⟩ := exists_between hC.lt
  obtain ⟨t₀, h0, hmin⟩ := hC.last hr hc
  have h0' : t₀ ∈ Ioo l b := ⟨h0.1, h0.2.trans_lt hc.2⟩
  have hmono : ∀ t ∈ Ioo l t₀, ∀ t' ∈ Ioo l t, τ t < τ t' := fun t ht t' ht' => by
    obtain ⟨a₀, ha₀⟩ := exists_between ht'.1
    obtain ⟨q, e, gL, ζ, Z, T, -, -, -, hf, hT, hL, hτ⟩ := right_long hr hpl h hC h0' hmin (a₀ := a₀) ⟨ha₀.1, ha₀.2.trans (ht'.2.trans ht.2)⟩
    have m1 : t ∈ Ioo a₀ t₀ := ⟨ha₀.2.trans ht'.2, ht.2⟩
    have m2 : t' ∈ Ioo a₀ t₀ := ⟨ha₀.2, ht'.2.trans ht.2⟩
    rw [hτ t m1, hτ t' m2]
    exact hT.anti (hL t' m2) (hL t m1) (hf.edge.mono m2 m1 ht'.2)
  refine ⟨t₀, h0.1, fun t ht => ?_⟩
  obtain ⟨a₀, ha₀⟩ := exists_between ht.1
  obtain ⟨q, e, gL, ζ, Z, T, he, hR, hB, hf, hT, hL, hτ⟩ := right_long hr hpl h hC h0' hmin (a₀ := a₀) ⟨ha₀.1, ha₀.2.trans ht.2⟩
  have har : ∀ s ∈ Ioo a₀ t₀, s ∈ Ioo l b := fun s hs => ⟨ha₀.1.trans hs.1, hs.2.trans h0'.2⟩
  have har0 : ∀ s ∈ Ioo a₀ t₀, s ∈ Ioo l t₀ := fun s hs => ⟨ha₀.1.trans hs.1, hs.2⟩
  have ht' : t ∈ Ioo a₀ t₀ := ⟨ha₀.2, ht.2⟩
  have hinj : InjOn (fun t : ℝ => F t) (Ioo a₀ t₀) := by
    have h2 : ∀ s ∈ Ioo a₀ t₀, ∀ s' ∈ Ioo a₀ t₀, s < s' → F s ≠ F s' := fun s hs s' hs' hlt h0 => by
      have h3 := hmono s' (har0 s' hs') s ⟨(har0 s hs).1, hlt⟩
      exact h3.ne (hC.uni s (har s hs) _ (hC.mem s' (har s' hs')).1 (by rw [← hC.val s' (har s' hs'), h0]))
    intro s hs s' hs' h0
    rcases lt_trichotomy s s' with h3 | h3 | h3
    · exact absurd h0 (h2 s hs s' hs' h3)
    · exact h3
    · exact absurd h0.symm (h2 s' hs' s hs h3)
  have m1 := hC.mem t (har t ht')
  have m2 := hj2 ⟨m1.1, (le_max_right _ _).trans_lt m1.2⟩
  have key := value_at (d := .right) (N := 1 - j) hk hr he hR hB h hS hΛ hf hT hL (fun s hs => ⟨hτ s hs, hC.val s (har s hs)⟩) hinj ht'
    fun n v hv hlt hn => by
      refine index_left (k := k) (θ := θ) hr h hl hΛ hC (har t ht') ⟨s₀, (le_max_left _ _).trans_lt m1.2, hlog⟩ ?_ (hmono t ht)
        (v := v) ⟨(har0 v hv).1, hlt⟩ hn
      have := m2.2
      rwa [N43_1Fin.ray_pos_eq hr.fine m1.1] at this
  have e1 : Side.right.select (-lam k) (lam k) - ((1 - j : ℤ) : ℝ) * (2 * π * chi k) =
      lam k - 2 * π * chi k + j * (2 * π * chi k) := by
    show lam k - _ = _; push_cast; ring
  rwa [e1] at key

end IGBlueprint.Lib.N62_1Fin
