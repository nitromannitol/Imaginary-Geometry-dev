import IGBlueprint.Lib.N28_2FinPerSpot
import IGBlueprint.Lib.N28_2FinPerLand

/-!
# Node 28.2, persistence: two ordinary rays in one sample, first part

`ahead_pull`: a chart with the arc ahead, seen in the half-plane. `wall_pull`: the wall of a landing seen in the
half-plane. `spot_read`: a reading of the gate line in the half-plane is a reading of the helper before its end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Lead GoodLine)

/-- **A chart with the arc ahead in the image is such a chart in the half-plane.** -/
theorem ahead_pull {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) {D W W' : Set ℂ} {p : ℂ} {N : Nest}
    {e : Side} {c b q q' : ℝ → ℂ} {τ σ s s' : ℝ} {T S : ℝ → ℝ} {χ : ℂ → ℂ} (hDΦ : D ⊆ Φ '' H)
    (hW : ∀ w ∈ H, Φ w ∈ D → (w ∈ W' ↔ Φ w ∈ W)) (hN : N.valid) (hL : Ahead D W p N e c τ χ q s)
    (hT : Twin Φ c b τ σ T) (hS : Twin Φ q q' s s' S) :
    Ahead (pre Φ D) W' (back Φ p) N e b σ (back Φ ∘ χ) q' s' := by
  have hiH : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hcs : cellOf D W p ⊆ D \ W := connectedComponentIn_subset _ _
  have hp : p ∈ D \ W := hcs (hL.base ▸ hL.bij.mapsTo hiH)
  have hHD : MapsTo χ H D := fun w hw => (hcs (hL.bij.mapsTo hw)).1
  have hcell := cell_pull hd hi hDΦ hW hp
  have h1 : ∀ᶠ t in 𝓝[<] τ, b (T t) ∈ H ∧ Φ (b (T t)) = c t := hT.pos.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  have h2 : ∀ᶠ t in 𝓝[>] s, q' (S t) ∈ H ∧ Φ (q' (S t)) = q t := hS.pos.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  refine ⟨(back_diff hd hi).comp hL.holo fun w hw => hDΦ (hHD hw), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcell]
    refine ⟨fun w hw => ⟨χ w, hL.bij.mapsTo hw, rfl⟩, fun w hw v hv he => hL.bij.injOn hw hv
      (back_inj (hDΦ (hHD hw)) (hDΦ (hHD hv)) he), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hL.bij.surjOn hq
    exact ⟨w, hw, rfl⟩
  · show back Φ (χ Complex.I) = _; rw [hL.base]
  · exact (back_diff hd hi).continuousOn.comp hL.cont fun w hw => hDΦ (hL.maps hw)
  · exact fun w hw v hv he => hL.inj hw hv (back_inj (hDΦ (hL.maps hw)) (hDΦ (hL.maps hv)) he)
  · intro w hw
    have h3 := hDΦ (hL.maps hw)
    exact ⟨back_mem h3, by show Φ (back Φ (χ w)) ∈ D; rw [back_eq h3]; exact hL.maps hw⟩
  · intro x hx
    have h4 := hL.maps (N37_3.mem_closure_points hN.2.2.1 hx)
    refine (hW _ (back_mem (hDΦ h4)) ?_).2 ?_
    · rw [back_eq (hDΦ h4)]; exact h4
    · rw [back_eq (hDΦ h4)]; exact hL.wall x hx
  · obtain ⟨x, hx, hx'⟩ := hL.back
    obtain ⟨T', hT', hT''⟩ := hT.lt'
    refine ⟨x ∘ T', hx.comp hT', ?_⟩
    filter_upwards [hT''.and (hT'.eventually (hx'.and h1))] with v ⟨a1, ⟨a2, a3⟩, a4, a5⟩
    refine ⟨a2, ?_⟩
    show back Φ (χ (x (T' v))) = b v
    rw [a3, ← a5, back_map hi a4, a1]
  · obtain ⟨y, hy, hy'⟩ := hL.ahead
    obtain ⟨S', hS', hS''⟩ := hS.gt'
    refine ⟨y ∘ S', hy.comp hS', ?_⟩
    filter_upwards [hS''.and (hS'.eventually (hy'.and h2))] with v ⟨a1, ⟨a2, a3⟩, a4, a5⟩
    refine ⟨a2, ?_⟩
    show back Φ (χ (y (S' v))) = q' v
    rw [a3, ← a5, back_map hi a4, a1]

variable {k : ℝ} {C : GateChart} {A c a b : Passage} {τ₀ τ₁ : ℝ → ℝ} {s₀ s₁ t₀ t₁ x y : ℝ} {m n : ℤ}

/-- A piece of a passage and of its gate line. -/
theorem piece_pull (hi : InjOn C.map H) {f g : Passage} {T : ℝ → ℝ} {q r v : ℝ} {j : ℤ} (hf : Lead k C f g T q r j)
    (hv : v ∈ Ioc q r) : ∀ w ∈ H, (w ∈ g.pos '' Ioc 0 (T v) ↔ C.map w ∈ f.pos '' Ioc q v) := by
  intro w hw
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

/-- **The wall of a landing seen in the half-plane.** -/
theorem wall_pull (hi : InjOn C.map H) (hA : Lead k C A a τ₀ s₀ s₁ m) (hc : Lead k C c b τ₁ t₀ t₁ n)
    (gb : GoodLine b y) {D : Set ℂ}
    (hDa : ∀ w ∈ H, C.map w ∈ D → w ∈ a.earlier 1 → w ∈ a.pos '' Ioc 0 (τ₀ s₁))
    (hDa' : a.pos '' Ioc 0 (τ₀ s₁) ⊆ a.earlier 1) {τ : ℝ} (hτ : τ ∈ Ioo t₀ t₁) :
    ∀ w ∈ H, C.map w ∈ D → (w ∈ a.earlier 1 ∪ b.earlier (τ₁ τ) ↔
      C.map w ∈ A.pos '' Ioc s₀ s₁ ∪ c.pos '' Ioc t₀ τ) := by
  intro w hw hwD
  refine or_congr ⟨fun h2 => (piece_pull hi hA ⟨hA.lt, le_rfl⟩ w hw).1 (hDa w hw hwD h2),
    fun h2 => hDa' ((piece_pull hi hA ⟨hA.lt, le_rfl⟩ w hw).2 h2)⟩ ?_
  exact (earlier_line gb (hc.mem ⟨hτ.1, hτ.2.le⟩) hw).trans (piece_pull hi hc ⟨hτ.1, hτ.2.le⟩ w hw)

/-- **A reading of the gate line is a reading of the helper before its end.** -/
theorem spot_read {U : Window} {h : Fld U} {h₀ : HField} (hC : DifferentiableOn ℂ C.map H) (hi : InjOn C.map H)
    (hl : Lift H C.map C.arg) (hcap : points C.cap ⊆ H) (hCU : MapsTo C.map (points C.cap) (points U))
    (he : coordField C.cap C.map C.arg (chi k) h = restrictField C.cap h₀)
    (hc : Lead k C c b τ₁ t₀ t₁ n) {D : Set ℂ} (hD : D ⊆ C.map '' points C.cap) (hDc : c.pos t₁ ∉ D) {N : Nest}
    (hN : N.valid) {e : Side} {τ : ℝ} (hτ : τ ∈ Ioo t₀ t₁) {χ : ℂ → ℂ} {α : ℂ → ℝ} (hχ : DifferentiableOn ℂ χ H)
    (hχi : InjOn χ H) (hHD : MapsTo χ H D) (hmaps : MapsTo χ (closure (points N.outer.inside)) D) (hα : Lift H χ α)
    (hread : ∃ σ' ∈ Ioo (0 : ℝ) 1,
      LandRead k N e (back C.map ∘ χ) (fun u => α u - C.arg (back C.map (χ u))) h₀ b.pos (τ₁ τ) σ') :
    ∃ τ' ∈ Ioo τ t₁, LandRead k N e χ α h c.pos τ τ' := by
  have hDΦ : D ⊆ C.map '' H := hD.trans (image_mono hcap)
  have hτ' : τ ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hτ
  have h1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 hc.lt.le
  obtain ⟨σ', hσ', hr⟩ := hread
  have hinner : ∀ w ∈ closure (points N.inner.inside), χ w ∈ D := fun w hw => hmaps (inner_sub_outer hN hw)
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
  refine field_pull hC hi hl hχ hχi hα hcap hCU he ?_ ?_
  · exact N4_1.inside_le_hWin hN.2.1
  · exact fun w hw => hD (hHD (N4_1.inside_le_hWin hN.2.1 hw))

end IGBlueprint.Lib.N28_2FinPer
