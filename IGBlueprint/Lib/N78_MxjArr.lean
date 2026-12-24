import IGBlueprint.Lib.N78_1FinCutF
import IGBlueprint.Lib.N78_1FinCutS
import IGBlueprint.Lib.N78_MwdTal

/-!
# Node 78.1, `CrossStep`: the arrival at the observed line

`Leave`: a path is in the region up to a time and off it from there on; both paths of a pair do so (`leave_first`, `leave_second`).
`same_arrival`, `tail_limit`: two such paths with a common tail arrive at the same point, and a function of the point has the same limit along both.
`arrives`: the limit of the disk coordinate along a path with a lift. `way_lands`: the landing of another lift from this limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mxj
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (Lifted)
open IGBlueprint.Lib.N78_FlfFin (Way)

attribute [-instance] IGBlueprint.curveTopology

/-- `X` is in `U` before the time `τ` and off `U` from `τ` on. -/
structure Leave (U : Set Sph) (X : Curve) (τ : ℝ) : Prop where
  pos : 0 < τ
  lt : τ < 1
  inside : ∀ t ∈ Ico 0 τ, X.run t ∈ U
  off : ∀ t ∈ Icc τ 1, X.run t ∉ U
  exit : X.firstTime (frontier U) = τ

section base
variable {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray}

theorem leave_first (hB : Base e x γ) (hM : (obs e δ x γ).good) : Leave (obs e δ x γ).region x.1 (arrive e x γ false) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := N78_FlfFin.exit_facts hB hM
  refine ⟨h4.1, h4.2, h5, fun t ht hU => connectedComponentIn_subset _ _ hU (Or.inl ?_), h3.symm⟩
  rw [show (obs e δ x γ).paths.1 = (aux e x γ false).join (x.1.part (arrive e x γ false) 1) from rfl, N42_1JoinGeometry.trace_join]
  · right
    rw [N47_3Fin.trace_part x.1 h4.1.le h4.2.le le_rfl]
    exact ⟨t, ht, rfl⟩
  · rw [N1_1J.part_start]; exact h1.symm

theorem leave_second (hB : Base e x γ) (hM : (obs e δ x γ).good) : Leave (obs e δ x γ).region x.2 (arrive e x γ true) := by
  obtain ⟨h0, h1, h2, -, -, h5, h6⟩ := N78_SexFin.exit_second hB hM
  refine ⟨h0, h1, fun t ht => h5 ⟨t, ht, rfl⟩, fun t ht hU => connectedComponentIn_subset _ _ hU (Or.inr ?_), h6⟩
  rw [show (obs e δ x γ).paths.2 = (aux e x γ true).join (x.2.part (arrive e x γ true) 1) from rfl, N42_1JoinGeometry.trace_join]
  · right
    rw [N47_3Fin.trace_part x.2 h0.le h1.le le_rfl]
    exact ⟨t, ht, rfl⟩
  · rw [N1_1J.part_start]; exact h2.symm

end base

section tail
variable {U : Set Sph} {X Y : Curve} {a b σ σ' : ℝ}

theorem Leave.ne (hX : Leave U X a) (hσ : σ ∈ Ico 0 a) : X.run σ ≠ X.run 1 := fun h =>
  hX.off 1 ⟨hX.lt.le, le_rfl⟩ (h ▸ hX.inside σ hσ)

/-- The two paths arrive at the same point. -/
theorem same_arrival (hX : Leave U X a) (hY : Leave U Y b) (hσ : σ ∈ Ico 0 a) (hσ' : σ' ∈ Ico 0 b) (h : Y.part σ' 1 = X.part σ 1) :
    X.run a = Y.run b := by
  obtain ⟨s, hs, h1, h2, -⟩ := N78_Mwd.tail_time (M := X) (M' := Y) ⟨hσ.1, hσ.2.le.trans hX.lt.le⟩ ⟨hσ'.1, hσ'.2.le.trans hY.lt.le⟩ h
    (hX.ne hσ) (t := b) ⟨hσ'.2.le, hY.lt.le⟩
  have has : a ≤ s := not_lt.1 fun hlt => hY.off b ⟨le_rfl, hY.lt.le⟩ (h1 ▸ hX.inside s ⟨hσ.1.trans hs.1, hlt⟩)
  have h3 : X.run a ∈ (Y.part σ' b).trace := by
    rw [← h2, N47_3Fin.trace_part X hσ.1 hs.1 hs.2]; exact ⟨a, ⟨hσ.2.le, has⟩, rfl⟩
  rw [N47_3Fin.trace_part Y hσ'.1 hσ'.2.le hY.lt.le] at h3
  obtain ⟨t, ht, e⟩ := h3
  rcases ht.2.eq_or_lt with h4 | h4
  · rw [← e, h4]
  · exact absurd (e ▸ hY.inside t ⟨hσ'.1.trans ht.1, h4⟩) (hX.off a ⟨le_rfl, hX.lt.le⟩)

/-- **The limit at the arrival** is the same along both paths. -/
theorem tail_limit (hX : Leave U X a) (hY : Leave U Y b) (hσ : σ ∈ Ico 0 a) (hσ' : σ' ∈ Ico 0 b) (h : Y.part σ' 1 = X.part σ 1)
    {E : Type*} {g : Sph → E} {l : Filter E} (hg : Tendsto (fun t => g (X.run t)) (𝓝[<] a) l) : Tendsto (fun t => g (Y.run t)) (𝓝[<] b) l := by
  have hz := same_arrival hX hY hσ hσ' h
  have ex : ∀ t ∈ Ico σ' b, ∃ s ∈ Ico σ a, X.run s = Y.run t := fun t ht => by
    obtain ⟨s, hs, h1, -⟩ := N78_Mwd.tail_time (M := X) (M' := Y) ⟨hσ.1, hσ.2.le.trans hX.lt.le⟩ ⟨hσ'.1, hσ'.2.le.trans hY.lt.le⟩ h
      (hX.ne hσ) (t := t) ⟨ht.1, ht.2.le.trans hY.lt.le⟩
    refine ⟨s, ⟨hs.1, not_le.1 fun hle => hX.off s ⟨hle, hs.2⟩ ?_⟩, h1⟩
    rw [h1]; exact hY.inside t ⟨hσ'.1.trans ht.1, ht.2⟩
  choose! f hf hfe using ex
  have near : ∀ᶠ t in 𝓝[<] b, t ∈ Ico σ' b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hσ'.2)] with t h1 h2 using ⟨le_of_lt h2, h1⟩
  have hfl : Tendsto f (𝓝[<] b) (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, near.mono fun t ht => (hf t ht).2⟩
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => near.mono fun t ht => (hf t ht).2.trans hc⟩
    set K : Set Sph := X.run '' Icc σ c
    have hK : IsClosed K := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
    have hzK : Y.run b ∉ K := by
      rintro ⟨s, hs, e⟩
      exact hX.off a ⟨le_rfl, hX.lt.le⟩ (hz ▸ e ▸ hX.inside s ⟨hσ.1.trans hs.1, hs.2.trans_lt hc⟩)
    have h1 : ∀ᶠ t in 𝓝[<] b, Y.run t ∈ Kᶜ :=
      ((N17_2Window.continuous_run Y).tendsto b).mono_left nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hzK)
    filter_upwards [h1, near] with t h2 h3
    exact not_le.1 fun hle => h2 ⟨f t, ⟨(hf t h3).1, hle⟩, hfe t h3⟩
  refine (hg.comp hfl).congr' (near.mono fun t ht => ?_)
  show g (X.run (f t)) = _
  rw [hfe t ht]

end tail

variable {I : AnnularCut} {X : Curve} {t₁ t₂ : ℝ} {β : ℝ → ℂ}

/-- The disk coordinate of a point of the sphere. -/
def coord (I : AnnularCut) (p : Sph) : ℂ := value (InverseOn I.outer.diskChart disc p)

theorem coord_read (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : coord I (I.logPoint w) = I.diskLog w := by
  show _ = value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w))))
  rw [N78_FlfFin.pt_value (N78_FlfFin.open_fine hI hw).2.2]; rfl

/-- **The limit along a lifted path.** -/
theorem arrives (hI : I.marked) {s : Bool} (l : Lifted I s X t₁ t₂ β) (hlt : t₁ < t₂) :
    ∃ L : ℂ, L.im = I.edgeAngle (β 1).im ∧ Tendsto (fun t => coord I (X.run t)) (𝓝[<] t₂) (𝓝 (Complex.exp L)) := by
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hd := sub_pos.2 hlt
  have e1 : β 1 = (I.modulus : ℂ) + (β 1).im * Complex.I := by rw [← l.finish]; exact (Complex.re_add_im _).symm
  obtain ⟨L, hL, hl⟩ := N79_1Pos.edge_log hI (β 1).im
  rw [← e1] at hl
  refine ⟨L, hL, ?_⟩
  set ρ : ℝ → ℝ := fun t => (t - t₁) / (t₂ - t₁) with hρ
  have hρ1 : ∀ᶠ t in 𝓝[<] t₂, ρ t ∈ Ico (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with t h1 h2
    have h1' : t < t₂ := h1
    have h2' : t₁ < t := h2
    exact ⟨div_nonneg (by linarith) hd.le, by rw [hρ, div_lt_one hd]; linarith⟩
  have hρc : Tendsto ρ (𝓝[<] t₂) (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hρ1.mono fun t ht => Ico_subset_Icc_self ht⟩
    have : Tendsto ρ (𝓝 t₂) (𝓝 (ρ t₂)) := Continuous.tendsto (by fun_prop) t₂
    rw [show ρ t₂ = 1 from div_self hd.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun t => β (ρ t)) (𝓝[<] t₂) (𝓝 (β 1)) := (l.cont 1 h11).tendsto.comp hρc
  have hp : ∀ᶠ t in 𝓝[<] t₂, 0 < (β (ρ t)).re :=
    ((Complex.continuous_re.tendsto _).comp hb).eventually (lt_mem_nhds (by rw [l.finish]; exact hm))
  have hs : ∀ᶠ t in 𝓝[<] t₂, β (ρ t) ∈ I.openStrip := by
    filter_upwards [hρ1, hp] with t h1 h2
    exact ⟨h2, lt_of_le_of_ne (l.closed _ (Ico_subset_Icc_self h1)).2 (l.before _ h1)⟩
  refine (hl.comp (tendsto_nhdsWithin_iff.2 ⟨hb, hs⟩)).congr' ?_
  filter_upwards [hρ1, hs] with t h1 h2
  show I.diskLog (β (ρ t)) = _
  rw [← coord_read hI h2, l.reads _ (Ico_subset_Icc_self h1), hρ, mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- **The landing** from the limit of the disk coordinate. -/
theorem way_lands (hI : I.marked) (W : Way I X t₁ t₂ β) (h1 : (β 1).re = I.modulus) {L : ℂ}
    (ht : Tendsto (fun t => coord I (X.run t)) (𝓝[<] t₂) (𝓝 (Complex.exp L))) :
    ∃ k : ℤ, I.edgeAngle (β 1).im = L.im + fullTurn * k := by
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set S : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ β t ∈ I.openStrip} with hS
  have hne : (𝓝[S] (1:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (W.free 1 h11)
  have e1 : β 1 = (I.modulus : ℂ) + (β 1).im * Complex.I := by rw [← h1]; exact (Complex.re_add_im _).symm
  obtain ⟨M, hM, hl⟩ := N79_1Pos.edge_log hI (β 1).im
  rw [← e1] at hl
  have hb : Tendsto β (𝓝[S] 1) (𝓝[I.openStrip] (β 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨(W.cont 1 h11).mono_left (nhdsWithin_mono _ fun t h => h.1),
      by filter_upwards [self_mem_nhdsWithin] with t h using h.2⟩
  have h3 : Tendsto (fun t : ℝ => t₁ + (t₂ - t₁) * t) (𝓝[S] 1) (𝓝[<] t₂) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Tendsto (fun t : ℝ => t₁ + (t₂ - t₁) * t) (𝓝 1) (𝓝 (t₁ + (t₂ - t₁) * 1)) := Continuous.tendsto (by fun_prop) 1
      rw [mul_one, add_sub_cancel] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t h
      have h5 : t < 1 := lt_of_le_of_ne h.1.2 fun e => (lt_irrefl I.modulus) (by
        have := (show (β t).re ∈ Ioo 0 I.modulus from h.2).2
        rwa [e, h1] at this)
      have := mul_lt_mul_of_pos_left h5 (sub_pos.2 W.lt)
      rw [mem_Iio]; linarith
  have h5 : Complex.exp M = Complex.exp L := by
    refine tendsto_nhds_unique (hl.comp hb) ((ht.comp h3).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t h
    show coord I (X.run (t₁ + (t₂ - t₁) * t)) = I.diskLog (β t)
    rw [← coord_read hI h.2, W.reads t h.1]
  obtain ⟨k, hk⟩ := N79_1Pos.exp_im_turn h5
  refine ⟨k, ?_⟩
  rw [← hM, hk]
  simp [fullTurn]; ring

end IGBlueprint.Lib.N78_Mxj
