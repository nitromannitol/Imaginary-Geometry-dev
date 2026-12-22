import IGBlueprint.Lib.N28_2FinPerPull
import IGBlueprint.Lib.N27_5FinLead

/-!
# Node 28.2, persistence: one sample of the landing of an ordinary helper

`inv_clock`: the inverse of a clock. `Lead.twin`: a passage led by a gate line and this line are twins at every
inner time. `spot_land`: if the gate line has a reading at each landing, the passage has a reading at its landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Lead GoodLine)

/-- The inverse of a clock. -/
theorem inv_clock {τ : ℝ → ℝ} {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (hc : ContinuousOn τ (Icc t₀ t₁))
    (hm : StrictMonoOn τ (Icc t₀ t₁)) : ∃ T : ℝ → ℝ, (∀ v ∈ Icc (τ t₀) (τ t₁), T v ∈ Icc t₀ t₁ ∧ τ (T v) = v) ∧
      ∀ t ∈ Ioo t₀ t₁, Tendsto T (𝓝[<] (τ t)) (𝓝[<] t) ∧ Tendsto T (𝓝[>] (τ t)) (𝓝[>] t) := by
  have hs : ∀ v ∈ Icc (τ t₀) (τ t₁), ∃ t ∈ Icc t₀ t₁, τ t = v := fun v hv =>
    intermediate_value_Icc h01.le hc hv
  choose! T hT hT' using hs
  have h0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h01.le
  have h1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 h01.le
  have hlt : ∀ v ∈ Icc (τ t₀) (τ t₁), ∀ u ∈ Icc t₀ t₁, (T v < u ↔ v < τ u) := fun v hv u hu => by
    have := hm.lt_iff_lt (hT v hv) hu
    rw [hT' v hv] at this; exact this.symm
  have hgt : ∀ v ∈ Icc (τ t₀) (τ t₁), ∀ u ∈ Icc t₀ t₁, (u < T v ↔ τ u < v) := fun v hv u hu => by
    have := hm.lt_iff_lt hu (hT v hv)
    rw [hT' v hv] at this; exact this.symm
  refine ⟨T, fun v hv => ⟨hT v hv, hT' v hv⟩, fun t ht => ?_⟩
  have ht' : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
  have h2 : τ t ∈ Ioo (τ t₀) (τ t₁) := ⟨hm h0 ht' ht.1, hm ht' h1 ht.2⟩
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
    · obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha ht.1)
      have hb : b ∈ Icc t₀ t₁ := ⟨(le_max_right _ _).trans hb1.le, hb2.le.trans ht.2.le⟩
      filter_upwards [Ioo_mem_nhdsLT (max_lt (hm hb ht' hb2) h2.1)] with v hv
      exact ((le_max_left _ _).trans_lt hb1).trans ((hgt v ⟨(le_max_right _ _).trans hv.1.le, hv.2.le.trans h2.2.le⟩ b hb).2
        ((le_max_left _ _).trans_lt hv.1))
    · filter_upwards [Ioo_mem_nhdsLT h2.1] with v hv
      exact ((hlt v ⟨hv.1.le, hv.2.le.trans h2.2.le⟩ t ht').2 hv.2).trans ha
    · filter_upwards [Ioo_mem_nhdsLT h2.1] with v hv
      exact (hlt v ⟨hv.1.le, hv.2.le.trans h2.2.le⟩ t ht').2 hv.2
  · refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT h2.2] with v hv
      exact ha.trans ((hgt v ⟨h2.1.le.trans hv.1.le, hv.2.le⟩ t ht').2 hv.1)
    · obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min ha ht.2)
      have hb : b ∈ Icc t₀ t₁ := ⟨ht.1.le.trans hb1.le, hb2.le.trans (min_le_right _ _)⟩
      filter_upwards [Ioo_mem_nhdsGT (lt_min (hm ht' hb hb1) h2.2)] with v hv
      exact ((hlt v ⟨h2.1.le.trans hv.1.le, hv.2.le.trans (min_le_right _ _)⟩ b hb).2
        (hv.2.trans_le (min_le_left _ _))).trans (hb2.trans_le (min_le_left _ _))
    · filter_upwards [Ioo_mem_nhdsGT h2.2] with v hv
      exact (hgt v ⟨h2.1.le.trans hv.1.le, hv.2.le⟩ t ht').2 hv.1

variable {k : ℝ} {C : GateChart} {A c a b : Passage} {τ₀ τ₁ : ℝ → ℝ} {s₀ s₁ t₀ t₁ x y : ℝ} {m n : ℤ}

/-- A passage and the gate line which leads it. -/
theorem twin_of_lead (h : Lead k C c b τ₁ t₀ t₁ n) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    Twin C.map c.pos b.pos t (τ₁ t) τ₁ := by
  obtain ⟨T, hT, hT'⟩ := inv_clock h.lt h.cont h.mono
  have h0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h.lt.le
  have h1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 h.lt.le
  have ht' : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
  refine ⟨h.tendsto_lt ht, h.tendsto_gt ht, ⟨T, (hT' t ht).1, ?_⟩, ⟨T, (hT' t ht).2, ?_⟩, ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (h.mono h0 ht' ht.1)] with v hv
    exact (hT v ⟨hv.1.le, hv.2.le.trans (h.mono ht' h1 ht.2).le⟩).2
  · filter_upwards [Ioo_mem_nhdsGT (h.mono ht' h1 ht.2)] with v hv
    exact (hT v ⟨(h.mono h0 ht' ht.1).le.trans hv.1.le, hv.2.le⟩).2
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv
    exact ⟨h.up ⟨hv.1, hv.2.le⟩, h.pos v ⟨hv.1, hv.2.le⟩⟩

/-- The past of a gate line in the half-plane is its open piece. -/
theorem earlier_line (h : GoodLine b y) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : w ∈ H) :
    w ∈ b.earlier σ ↔ w ∈ b.pos '' Ioc 0 σ := by
  have hI := h.I
  have hsub : b.I ∩ Iic σ = Ioc 0 σ := by
    rw [hI]; ext v; exact ⟨fun hv => ⟨hv.1.1, hv.2⟩, fun hv => ⟨⟨hv.1, hv.2.trans_lt hσ.2⟩, hv.2⟩⟩
  constructor
  · intro h1
    have h2 : b.earlier σ ⊆ b.pos '' Icc 0 σ := by
      refine closure_minimal ?_ (isCompact_Icc.image_of_continuousOn
        (h.cont.mono fun v hv => ⟨hv.1, hv.2.trans_lt hσ.2⟩)).isClosed
      rw [hsub]; exact image_mono Ioc_subset_Icc_self
    obtain ⟨v, hv, rfl⟩ := h2 h1
    refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, hv.2⟩, rfl⟩
    rintro rfl
    rw [h.2.1] at hw
    exact absurd hw (by show ¬ (0 : ℝ) < ((y : ℂ)).im; simp)
  · rintro ⟨v, hv, rfl⟩
    exact subset_closure ⟨v, by rw [hsub]; exact hv, rfl⟩

theorem inner_sub_outer {N : Nest} (hN : N.valid) : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) := by
  refine closure_mono fun w hw => ?_
  have h1 : pt w ∈ onSphere N.inner.inside := ⟨w, hw, rfl⟩
  obtain ⟨v, hv, he⟩ := hN.2.2.2.2.2.2.1 (hN.2.2.2.1.2.2.1 h1)
  rwa [← OnePoint.coe_injective he]

/-- **One sample of the landing of an ordinary helper.** The domain `D` is so small that in the gate it meets the first
line only on its cut piece, lies in the cap, and does not contain the end of the helper. -/
theorem spot_land {U : Window} {h : Fld U} {h₀ : HField} (hC : DifferentiableOn ℂ C.map H) (hi : InjOn C.map H)
    (hl : Lift H C.map C.arg) (hcap : points C.cap ⊆ H) (hCU : MapsTo C.map (points C.cap) (points U))
    (he : coordField C.cap C.map C.arg (chi k) h = restrictField C.cap h₀)
    (hA : Lead k C A a τ₀ s₀ s₁ m) (hc : Lead k C c b τ₁ t₀ t₁ n) (gb : GoodLine b y) {D : Set ℂ}
    (hD : D ⊆ C.map '' points C.cap) (hDa : ∀ w ∈ H, C.map w ∈ D → w ∈ a.earlier 1 → w ∈ a.pos '' Ioc 0 (τ₀ s₁))
    (hDa' : a.pos '' Ioc 0 (τ₀ s₁) ⊆ a.earlier 1) (hDc : c.pos t₁ ∉ D) {N : Nest} (hN : N.valid) {e : Side} {p : ℂ}
    {τ : ℝ} (hτ : τ ∈ Ioo t₀ t₁) {χ : ℂ → ℂ} {α : ℂ → ℝ}
    (hL : Lands D (A.pos '' Ioc s₀ s₁ ∪ c.pos '' Ioc t₀ τ) p N e c.pos τ χ) (hα : Lift H χ α)
    (hread : ∀ (χ' : ℂ → ℂ) (ω : ℂ → ℝ),
      Lands (pre C.map D) (a.earlier 1 ∪ b.earlier (τ₁ τ)) (back C.map p) N e b.pos (τ₁ τ) χ' → Lift H χ' ω →
        ∃ σ' ∈ Ioo (0 : ℝ) 1, LandRead k N e χ' ω h₀ b.pos (τ₁ τ) σ') :
    ∃ τ' ∈ Ioo τ t₁, LandRead k N e χ α h c.pos τ τ' := by
  have hDΦ : D ⊆ C.map '' H := hD.trans (image_mono hcap)
  have hτ' : τ ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hτ
  have h0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 hc.lt.le
  have h1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 hc.lt.le
  have hσ : τ₁ τ ∈ Ioo (0 : ℝ) 1 := hc.mem ⟨hτ.1, hτ.2.le⟩
  -- pieces of the leads
  have piece : ∀ {f g : Passage} {T : ℝ → ℝ} {q r v : ℝ} {j : ℤ}, Lead k C f g T q r j → v ∈ Ioc q r → ∀ w ∈ H,
      (w ∈ g.pos '' Ioc 0 (T v) ↔ C.map w ∈ f.pos '' Ioc q v) := by
    intro f g T q r v j hf hv w hw
    have hqv : ContinuousOn T (Icc q v) := hf.cont.mono (Icc_subset_Icc le_rfl hv.2)
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hv.1.le hqv (by rw [hf.zero]; exact ⟨hu.1.le, hu.2⟩)
      have ht0 : q < t := lt_of_le_of_ne ht.1 fun h2 => by
        rw [← h2, hf.zero] at hu; exact lt_irrefl _ hu.1
      exact ⟨t, ⟨ht0, ht.2⟩, (hf.pos t ⟨ht0, ht.2.trans hv.2⟩).symm⟩
    · rintro ⟨t, ht, h2⟩
      have ht' : t ∈ Ioc q r := ⟨ht.1, ht.2.trans hv.2⟩
      refine ⟨T t, ⟨hf.pos_of ht', hf.mono.monotoneOn (Ioc_subset_Icc_self ht') (Ioc_subset_Icc_self hv) ht.2⟩, ?_⟩
      exact hi (hf.up ht') hw ((hf.pos t ht').trans h2)
  have hwall : ∀ w ∈ H, C.map w ∈ D → (w ∈ a.earlier 1 ∪ b.earlier (τ₁ τ) ↔
      C.map w ∈ A.pos '' Ioc s₀ s₁ ∪ c.pos '' Ioc t₀ τ) := by
    intro w hw hwD
    refine or_congr ⟨fun h2 => (piece hA ⟨hA.lt, le_rfl⟩ w hw).1 (hDa w hw hwD h2),
      fun h2 => hDa' ((piece hA ⟨hA.lt, le_rfl⟩ w hw).2 h2)⟩ ?_
    exact (earlier_line gb hσ hw).trans (piece hc ⟨hτ.1, hτ.2.le⟩ w hw)
  have hHD : MapsTo χ H D := fun w hw => (connectedComponentIn_subset _ _ (hL.bij.mapsTo hw)).1
  have hL' := lands_pull hC hi hDΦ hwall hN hL (twin_of_lead hc hτ)
  have hω := lift_pull hC hi hl hL.holo (fun w hw => hDΦ (hHD hw)) hα
  obtain ⟨σ', hσ', hr⟩ := hread _ _ hL' hω
  have hinner : ∀ w ∈ closure (points N.inner.inside), χ w ∈ D := fun w hw => hL.maps (inner_sub_outer hN hw)
  -- the reading ends before the end of the helper
  have hrun : ∀ v ∈ Icc (τ₁ τ) σ', b.pos v ∈ pre C.map D := by
    intro v hv
    obtain ⟨_, _, _, _, hR⟩ := hr
    obtain ⟨hlt, ⟨ρ, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hR
    have h9 : ρ v ∈ Icc (0 : ℝ) 1 := by
      rw [← h4, ← h5]
      exact ⟨h3.monotoneOn (left_mem_Icc.2 hlt.le) hv hv.1, h3.monotoneOn hv (right_mem_Icc.2 hlt.le) hv.2⟩
    rw [h6 v hv]
    have h10 := hinner _ (h7 _ h9)
    exact ⟨back_mem (hDΦ h10), by show C.map (back C.map _) ∈ D; rw [back_eq (hDΦ h10)]; exact h10⟩
  have hlt : τ₁ τ < σ' := by obtain ⟨_, _, _, _, hR⟩ := hr; exact hR.lt
  have hend : σ' < τ₁ t₁ := by
    by_contra h2
    have h3 := hrun (τ₁ t₁) ⟨hc.mono.monotoneOn hτ' h1 hτ.2.le, not_lt.1 h2⟩
    exact hDc (by rw [← hc.pos t₁ ⟨hc.lt, le_rfl⟩]; exact h3.2)
  obtain ⟨τ', ht1, ht2⟩ := intermediate_value_Icc hτ.2.le (hc.cont.mono (Icc_subset_Icc hτ.1.le le_rfl)) ⟨hlt.le, hend.le⟩
  have h2 : τ < τ' := lt_of_le_of_ne ht1.1 fun h3 => by rw [← h3] at ht2; exact hlt.ne ht2
  have h3 : τ' < t₁ := lt_of_le_of_ne ht1.2 fun h3 => by rw [h3] at ht2; exact hend.ne ht2.symm
  have hsub : Icc τ τ' ⊆ Icc t₀ t₁ := Icc_subset_Icc hτ.1.le h3.le
  refine ⟨τ', ⟨h2, h3⟩, read_push hr ?_ (fun w hw => hDΦ (hinner w hw)) h2 (hc.cont.mono hsub) (hc.mono.mono hsub) rfl ht2
    fun t ht => (hc.pos t ⟨hτ.1.trans_le ht.1, ht.2.trans h3.le⟩).symm⟩
  refine field_pull hC hi hl hL.holo hL.bij.injOn hα hcap hCU he ?_ ?_
  · exact N4_1.inside_le_hWin hN.2.1
  · exact fun w hw => hD (hHD (N4_1.inside_le_hWin hN.2.1 hw))

end IGBlueprint.Lib.N28_2FinPer
