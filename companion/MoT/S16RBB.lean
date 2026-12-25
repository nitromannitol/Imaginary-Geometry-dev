import MoT.S16RBA
import MoT.Anc16Def
import MoT.S13C0

/-!
# 16.Rb: the list of the pieces and the matching of the shores in another chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16RB

variable {γ : ℝ} {a b : ℂ} {τ : ℝ ≃o ℝ} {c c' : Curve}

/-- The piece in the chart `z ↦ b z`, with the times read on the clock `τ`. -/
def movePiece (b : ℂ) (τ : ℝ ≃o ℝ) (p : Piece) : Piece :=
  ⟨mul b '' p.U, mul b ∘ p.F, fun s => τ (p.a s), fun s => τ (p.b s), fun s x => τ (p.u s x)⟩

theorem runs_move (h : Moved b τ c c') {F : SphereMap} {s : Side} {x y : ℝ} {u : ℝ → ℝ} (hr : RunsAlong F s c x y u) :
    RunsAlong (mul b ∘ F) s c' (τ x) (τ y) fun v => τ (u v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
  refine ⟨h.zero ▸ τ.monotone h0, τ.strictMono h1, h.one ▸ τ.monotone h2, τ.continuous.comp_continuousOn h3,
    fun v hv w hw hvw => τ.strictMono (h4 hv hw hvw), ?_, fun v hv => ?_⟩
  · rw [← τ.image_Ioo, ← h5, image_image]
  · rw [h.run, ← h6 v hv]; rfl

theorem piece_move (h : Moved b τ c c') {p : Piece} (hp : IsPiece planeRegion (fun _ => c) p) :
    IsPiece planeRegion (fun _ => c') (movePiece b τ p) := by
  refine ⟨?_, fun s => ⟨⟨extended_mul h.ne (hp.2 s).1.1, ?_, ?_⟩, runs_move h (hp.2 s).2⟩⟩
  · have := isComp_mul h.ne hp.1
    rwa [mul_sdiff h.ne, plane_mul h.ne, image_union, ← h.trace] at this
  · show mul b (p.F (pt 0)) = c'.run (τ (p.a s))
    rw [h.run, (hp.2 s).1.2.1]
  · show mul b (p.F pole) = c'.run (τ (p.b s))
    rw [h.run, (hp.2 s).1.2.2]

/-- The list in the other chart. The fields of the pieces are the same. -/
def moveList (b : ℂ) (τ : ℝ ≃o ℝ) (d : CutData) : CutData := ⟨d.idx, fun m => movePiece b τ (d.piece m), d.out⟩

theorem planeRegion_top : planeRegion = onSphere (⊤ : Window) := rfl

/-- **A list of the pieces goes to a list of the pieces.** -/
theorem slitCut_move {q : Dec ⊤ 1} (ha : a ≠ 0) (h : Moved a⁻¹ τ (q.2 0) ((mulDec γ a q).2 0)) {d : CutData} (hd : IsSlitCut γ q d) :
    IsSlitCut γ (mulDec γ a q) (moveList a⁻¹ τ d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' hi hU => ?_, fun i l h' c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l, f, c, e1, hp, rfl⟩ := h1 m l' g hm
    obtain ⟨i0, rfl⟩ := S13C0.single_eq e1
    have hsub : mul a⁻¹ '' (d.piece m).U ⊆ planeRegion := by
      rw [← plane_mul h.ne]
      refine image_mono ?_
      obtain ⟨z, -, e⟩ := hp.1
      rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    refine ⟨0, (mulDec γ a (f, c)).1, (mulDec γ a (f, c)).2, ?_, piece_move h hp, ?_⟩
    · show RawChain.single _ (d.idx m) = _
      rw [i0]; rfl
    · exact (chg_mul γ ha (conf_mul_plane ha) (hp.2 .left).1.1 hsub f).symm
  · exact h2 m m' hm hm' hi ((mul_inj h.ne).image_injective hU)
  · obtain ⟨rfl, e⟩ := S13C0.single_eq hi
    have hc : c = (mulDec γ a q).2 := (congrArg Prod.snd e).symm
    subst hc
    obtain ⟨m, hm, hi, hU⟩ := h3 0 0 q.1 q.2 rfl _ (piece_move h.symm hp)
    refine ⟨m, hm, hi, ?_⟩
    show mul a⁻¹ '' (d.piece m).U = p.U
    rw [hU]
    show mul a⁻¹ '' (mul (a⁻¹)⁻¹ '' p.U) = p.U
    rw [image_image]
    simp only [mul_inv_right h.ne, image_id']
  · rw [show lab (moveList a⁻¹ τ d).out m < lab (moveList a⁻¹ τ d).out m' ↔ lab d.out m < lab d.out m' from Iff.rfl, h4 m m' hm hm']
    have hl : ∀ i, lab (RawChain.single (mulDec γ a q)) i = lab (RawChain.single q) i := fun i => by
      by_cases hi : i = 0 <;> simp [lab, RawChain.single, hi]
    show _ ↔ lab _ (d.idx m) < lab _ (d.idx m') ∨ (d.idx m = d.idx m' ∧ τ _ < τ _)
    rw [hl, hl, τ.lt_iff_lt]

theorem onceDense_move (h : Moved b τ c c') (hc : S13C0.OnceDense c) : S13C0.OnceDense c' := by
  intro x y hx hxy hy
  obtain ⟨t, ht, hu⟩ := hc (τ.symm x) (τ.symm y) (h.symm.zero ▸ τ.symm.monotone hx) (τ.symm.strictMono hxy)
    (h.symm.one ▸ τ.symm.monotone hy)
  refine ⟨τ t, ⟨τ.symm_apply_lt.1 ht.1, τ.lt_symm_apply.1 ht.2⟩, fun u hu' e => ?_⟩
  obtain ⟨v, rfl⟩ := τ.surjective u
  rw [h.run, h.run] at e
  rw [hu v (h.mem_Icc.1 hu') (mul_inj h.ne e)]

/-! ## The lengths and the contacts -/

theorem shore_move {d : CutData} (hd : ∀ m, (d.out m).isSome → ∀ s, ContinuousOn ((d.piece m).u s) (Ioi 0)) (s : Side) :
    shoreLen γ (moveList b τ d) s = (shoreLen γ d s).map τ := by
  have hm : Measurable τ := τ.continuous.measurable
  unfold shoreLen
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext m
  show (if (d.out m).isSome then (bankLen γ (fieldAt d.out m) s).map (fun x => τ ((d.piece m).u s x)) else 0) = _
  split_ifs with h
  · have hu : AEMeasurable ((d.piece m).u s) (bankLen γ (fieldAt d.out m) s) := (hd m h s).aemeasurable measurableSet_Ioi
    exact (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hu).symm
  · exact (Measure.map_zero _).symm

theorem map_time (μ : Measure ℝ) (A : Set ℝ) : (μ.map τ) (τ '' A) = μ A := by
  have := (τ.toHomeomorph.measurableEmbedding).map_apply μ (τ '' A)
  exact this.trans (by rw [show (⇑τ.toHomeomorph ⁻¹' (τ '' A)) = A from preimage_image_eq _ τ.injective])

theorem clock_back (h : Moved b τ c c') {μ : Measure ℝ} (H : LengthClock (μ.map τ)) : LengthClock μ := by
  have e : ∀ t, (μ.map τ) (Iic (τ t)) = μ (Iic t) := fun t => by rw [← τ.image_Iic, map_time]
  have e0 : τ '' Ioo 0 1 = Ioo 0 1 := by rw [τ.image_Ioo, h.zero, h.one]
  refine ⟨?_, fun t ht => ?_, fun t ht t' ht' htt => ?_, ?_, ?_⟩
  · rw [← map_time (τ := τ) μ, image_compl_eq τ.bijective, e0]; exact H.carried
  · rw [← e]; exact H.finite _ (h.mem_Ioo.2 ht)
  · have := H.mono (h.mem_Ioo.2 ht) (h.mem_Ioo.2 ht') (τ.strictMono htt)
    simpa only [e] using this
  · have := H.cont.comp τ.continuous.continuousOn fun t ht => h.mem_Ioo.2 ht
    exact this.congr fun t _ => by simp only [Function.comp, e]
  · rw [← H.onto]
    nth_rewrite 2 [← e0]
    rw [image_image]
    simp only [e]

theorem multiple_move (h : Moved b τ c c') : multipleTimes c' = τ '' multipleTimes c := by
  ext t
  obtain ⟨t, rfl⟩ := τ.surjective t
  rw [τ.injective.mem_set_image]
  refine and_congr h.mem_Ioo ⟨fun ⟨u, hu, hne, e⟩ => ?_, fun ⟨u, hu, hne, e⟩ => ?_⟩
  · obtain ⟨u, rfl⟩ := τ.surjective u
    rw [h.run, h.run] at e
    exact ⟨u, h.mem_Icc.1 hu, fun e' => hne (congrArg τ e'), mul_inj h.ne e⟩
  · exact ⟨τ u, h.mem_Icc.2 hu, fun e' => hne (τ.injective e'), by rw [h.run, h.run, e]⟩

theorem lift_move (h : Moved b τ c c') {L : ℝ → ℂ} (hL : IsLogLift c L) :
    IsLogLift c' fun t => L (τ.symm t) + Complex.log b := by
  have hm : MapsTo τ.symm (Ioo 0 1) (Ioo 0 1) := fun t ht => h.symm.mem_Ioo.2 ht
  refine ⟨(hL.1.comp τ.symm.continuous.continuousOn hm).add continuousOn_const, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := τ.surjective t
  show c'.run (τ t) = pt (Complex.exp (L (τ.symm (τ t)) + Complex.log b))
  rw [h.run, hL.2 t (h.mem_Ioo.1 ht), mul_pt, τ.symm_apply_apply, Complex.exp_add, Complex.exp_log h.ne, mul_comm]

/-- The pair of clocks. -/
def pairTime (τ : ℝ ≃o ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ := τ.toHomeomorph.prodCongr τ.toHomeomorph

theorem pairTime_apply (x : ℝ × ℝ) : pairTime τ x = (τ x.1, τ x.2) := rfl

theorem contacts_move (h : Moved b τ c c') (L : ℝ → ℂ) :
    pairTime τ ⁻¹' liftContacts (fun t => L (τ.symm t) + Complex.log b) = liftContacts L := by
  ext ⟨x, y⟩
  show (τ x ∈ Ioo (0 : ℝ) 1 ∧ τ y ∈ Ioo (0 : ℝ) 1 ∧
    L (τ.symm (τ y)) + Complex.log b = L (τ.symm (τ x)) + Complex.log b + 2 * π * Complex.I) ↔ _
  rw [h.mem_Ioo, h.mem_Ioo, τ.symm_apply_apply, τ.symm_apply_apply, add_right_comm, add_left_inj]
  rfl

theorem pinch_move (d : CutData) : pairTime τ ⁻¹' pinchPairs (moveList b τ d) = pinchPairs d := by
  ext ⟨x, y⟩
  show (∃ m, (d.out m).isSome ∧ ((τ x, τ y) = (τ _, τ _) ∨ (τ x, τ y) = (τ _, τ _))) ↔ ∃ m, (d.out m).isSome ∧ (_ ∨ _)
  simp only [Prod.mk.injEq, τ.injective.eq_iff]

/-- **The matching of the shores in the new chart gives the one in the old chart.** -/
theorem matches_back {q : Dec ⊤ 1} {c' : Curve} (h : Moved b τ (q.2 0) c') {d : CutData} (hd : IsSlitCut γ q d)
    (H : SlitMatches γ c' (moveList b τ d)) : SlitMatches γ (q.2 0) d := by
  have hu : ∀ m, (d.out m).isSome → ∀ s, ContinuousOn ((d.piece m).u s) (Ioi 0) := fun m hm s => by
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, f, c, -, hp, -⟩ := hd.1 _ _ _ hg
    exact (hp.2 s).2.2.2.2.1
  have hs := shore_move (γ := γ) (b := b) (τ := τ) hu
  have e : ∀ s t, shoreLen γ (moveList b τ d) s (Iic (τ t)) = shoreLen γ d s (Iic t) := fun s t => by
    rw [hs, ← τ.image_Iic, map_time]
  refine ⟨?_, fun s => ?_, fun s => ?_, fun m s hm => ?_, ?_, fun L hL => ?_⟩
  · have := H.shores
    rw [hs, hs] at this
    ext A _
    rw [← map_time (τ := τ), this, map_time]
  · have := H.multiple s
    rwa [hs, multiple_move h, map_time] at this
  · have := H.clock s
    rw [hs] at this
    exact clock_back h this
  · have := H.pinch m s hm
    rw [← e, ← e]; exact this
  · obtain ⟨L, hL⟩ := H.contacts.1
    exact ⟨_, lift_move h.symm hL⟩
  · have h1 := congrArg (fun A => pairTime τ ⁻¹' A) (H.contacts.2 _ (lift_move h hL))
    simp only [contacts_move h, preimage_inter, (pairTime τ).preimage_closure, pinch_move] at h1
    rw [h1]
    congr 1
    ext ⟨x, y⟩
    exact and_congr h.mem_Ioo h.mem_Ioo

end MoT.S16RB
