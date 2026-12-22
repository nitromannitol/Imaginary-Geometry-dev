import IGBlueprint.Lib.N27_3K7Frame
import IGBlueprint.Lib.N27_3K7Fib
import IGBlueprint.Lib.N26_1FinPlate

/-!
# Node 27.3, piece K7: the comparison in one fibre of the joint law

`tip_mean`: in the common chart the mean of the field given both pasts has the heights of one free root.
`site`: at a common new tip there are a reading region and a neighbourhood of the arc of the first ray, such that
the readings of the field agree for almost every sample of the free field in the open rest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_3K1 (rcd_geo)
open IGBlueprint.Lib.N27_1Fin (FlatAt)

theorem heights_sub (k c c' x : ℝ) (u : ℂ) : heights k c x u - heights k c' x u = c - c' := by
  unfold heights; ring

/-- A chart anchored at the tip leaves every compact set off the past at the boundary near the tip. -/
theorem anch_proper {ψ : ℂ → ℂ} {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) (hA : Anchored ψ z r 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ L : Set ℂ, Disjoint L (hul z r) → IsCompact L →
      ∀ᶠ u in 𝓝[H] (t : ℂ), ψ u ∉ L := by
  obtain ⟨κ, δ, hδ, hf, h0, he⟩ := hA
  refine ⟨δ, hδ, fun t ht L hL hLc => ?_⟩
  have htb : (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, sub_zero, Complex.norm_real]; exact ht
  obtain ⟨s, hs, hsb⟩ := Metric.isOpen_iff.1 isOpen_ball _ htb
  have hf' : FlatAt κ t s := hf.mono hsb
  have h1 := FlatAt_tendsto_H hf' hs
  rw [N27_1Fin.FlatAt.value hf' hs] at h1
  have h2 := (N27_3K2.bank_tendsto (z := z) hg (κ t).re).comp h1
  have h3 := h2.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h =>
    disjoint_left.1 hL h (N27_3K2.bank_real_mem hg (κ t).re))
  filter_upwards [h3, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with u h4 h5 h6
  rw [he ⟨h5, h6⟩]; exact h4

/-- **The mean in the common chart.** -/
theorem tip_mean {k : ℝ} (hk : flowing k) {V : Window} {e : PlaneRay} {τ T : ℝ} {z : ℂ} {C : GateChart} {o : Opening}
    {c : ℝ} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {m : ℤ} (S : Spot k V e τ T z C 0 o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m)
    (hA : Anchored C.map z (rcd e τ) 0) (θ : ℝ) {g : ℂ → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hg : ∀ t : ℝ, t ∈ Ioo (-δ₁) δ₁ → Tendsto (fun u => g (N27_3Fin.bank z (rcd e τ) u) -
      ownMean k θ z (rcd e τ) (N27_3Fin.bank z (rcd e τ) u)) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → Tendsto (fun u => g (C.map u) - chi k * C.arg u -
      heights k (-θ * chi k + m * period k) 0 u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨ε₁, hε₁, h1⟩ := S.fit.heights S.hg S.hτ S.haw S.new.X hk θ
  obtain ⟨κ, δ₂, hδ₂, hf, h0, he⟩ := hA
  have hc : ContinuousAt κ ((0 : ℝ) : ℂ) :=
    hf.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₂))
  have h2 : ∀ᶠ u in 𝓝 ((0 : ℝ) : ℂ), κ u ∈ ball (0 : ℂ) δ₁ := by
    refine hc (isOpen_ball.mem_nhds ?_)
    rw [h0]; exact mem_ball_self hδ₁
  obtain ⟨ε₂, hε₂, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min ε₁ (min ε₂ δ₂), lt_min hε₁ (lt_min hε₂ hδ₂), fun t ht => ?_⟩
  have t1 := ht.trans_le (min_le_left _ _)
  have t2 := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have t3 := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmem : ∀ {s : ℝ}, |t| < s → (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) s := fun h => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, sub_zero, Complex.norm_real]; exact h
  obtain ⟨s, hs, hsb⟩ := Metric.isOpen_iff.1 isOpen_ball _ (hmem t3)
  have hf' : FlatAt κ t s := hf.mono hsb
  have h4 := FlatAt_tendsto_H hf' hs
  have hv := N27_1Fin.FlatAt.value hf' hs
  rw [hv] at h4
  have h5 := h3 _ (hmem t2)
  rw [hv, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h5
  have h6 := (hg _ (abs_lt.1 h5)).comp h4
  have h7 := h6.add (h1 t (by rwa [sub_zero]))
  rw [add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hmem t3))] with u h8 h9
  have h10 := he ⟨h8, h9⟩
  simp only [Function.comp] at h10 ⊢
  rw [← h10]
  show _ - ownMean k θ z (rcd e τ) (C.map u) + (ownMean k θ z (rcd e τ) (C.map u) - _ - _) = _
  ring

theorem points_rest {U : Window} {z : Fin 2 → ℂ} {r : Fin 2 → Rcd} (hr : ∀ i, (r i).2.geometricTo (r i).1) :
    points (rest U z r) = points U \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) :=
  (U.isOpen.sdiff ((N27_3K2.isClosed_hul (hr 0)).union (N27_3K2.isClosed_hul (hr 1)))).interior_eq

/-- **The comparison at a common new tip, for one record.** -/
theorem site {k : ℝ} (hk : flowing k) {U : Window} (hU : Greenian U) {V : Fin 2 → Window} {e : Fin 2 → PlaneRay}
    {τ T : Fin 2 → ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} (hN : ∀ i, New (e i) (τ i))
    (hg : ∀ i, (e i).geometricTo (T i)) (hτ : ∀ i, τ i ≤ T i) {b : ℚ × ℚ × ℚ} (hbU : rb b ⊆ points U)
    (htip : crv (z 0) (e 0) (τ 0) = crv (z 1) (e 1) (τ 1)) (hmem : crv (z 0) (e 0) (τ 0) ∈ rb b)
    (hz : ∀ i, z i ∉ rb b)
    (hsame : hul (z 0) (rcd (e 0) (τ 0)) ∩ rb b = hul (z 1) (rcd (e 1) (τ 1)) ∩ rb b)
    (hV : ∀ i w, w + z i ∈ closure (rb b) → w ∈ points (V i)) {r : ℝ} (hr : τ 0 < r)
    (hcont : ContinuousOn (crv (z 0) (e 0)) (Icc (τ 0) r))
    (harc : ∀ t ∈ Ioc (τ 0) r, crv (z 0) (e 0) t ∈ rb b \ hul (z 0) (rcd (e 0) (τ 0))) {g : ℂ → ℝ}
    (hgh : Harmonic (points (rest U z fun i => rcd (e i) (τ i))) g)
    (hgb : ∀ i, tipOf (z i) (rcd (e i) (τ i)) ∉
        closure (hul (z i.rev) (rcd (e i.rev) (τ i.rev)) \ hul (z i) (rcd (e i) (τ i))) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (-δ) δ → Tendsto (fun u => g (N27_3Fin.bank (z i) (rcd (e i) (τ i)) u) -
        ownMean k (θ i) (z i) (rcd (e i) (τ i)) (N27_3Fin.bank (z i) (rcd (e i) (τ i)) u)) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ (F : Rat3) (ε : ℝ), 0 < ε ∧ rgn (z 0) F ⊆ rb b ∧ ∀ D' : Set ℂ, IsOpen D' →
      crv (z 0) (e 0) '' Icc (τ 0) r ⊆ D' → D' ⊆ thickening ε (crv (z 0) (e 0) '' Icc (τ 0) r) →
      (∀ i, Ready (V i) (Seed.flow k 0 0).ρ ((· + z i) ⁻¹' D') ((· + z i) ⁻¹' rgn (z 0) F) (e i) (τ i)) ∧
      ∀ (A W : Fin 2 → Window) (Φ : Fin 2 → (Ix → ℝ) → Cd), (∀ i, Measurable (Φ i)) →
        (∀ i, Reads k (V i) (A i) (e i) (τ i) ((· + z i) ⁻¹' D') ((· + z i) ⁻¹' rgn (z 0) F) (Φ i)) →
        (∀ i, points (W i) = (· + z i) ⁻¹' rgn (z 0) F \ (e i).trace (τ i)) →
        ∀ᵐ f ∂gffLaw (rest U z fun i => rcd (e i) (τ i)) g,
          sft (z 0) (Φ 0 (rd (A 0) (W 0) (pullAdd (W 0) (fun v => v + z 0) (fun _ => θ 0 * chi k) f))) =
            sft (z 1) (Φ 1 (rd (A 1) (W 1) (pullAdd (W 1) (fun v => v + z 1) (fun _ => θ 1 * chi k) f))) := by
  obtain ⟨C, o, c, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, Fr, hAC⟩ := exists_frame hk hN hg hτ htip hmem hz hsame hV hr hcont harc
  have hgr : ∀ i, (rcd (e i) (τ i)).2.geometricTo (rcd (e i) (τ i)).1 := fun i => rcd_geo (hg i) (hτ i)
  have hB := points_rest (U := U) (z := z) (r := fun i => rcd (e i) (τ i)) hgr
  set B := rest U z fun i => rcd (e i) (τ i) with hBd
  have hob : IsOpen (rb b) := isOpen_ball
  have hCB : MapsTo C.map H (points B) := fun u hu => by
    rw [hB]
    exact ⟨hbU (Fr.sub (subset_closure ⟨u, hu, rfl⟩)), fun h => h.elim (Fr.off 0 hu) (Fr.off 1 hu)⟩
  have hBG : Greenian B := by
    refine ⟨⟨C.map Complex.I, hCB (by show (0 : ℝ) < Complex.I.im; simp)⟩, N26_1Fin.adm_mono hU.2 fun w hw => ?_⟩
    have h1 : w ∈ points B := hw
    rw [hB] at h1; exact h1.1
  -- the boundary behaviour
  have hsm : ∀ i : Fin 2, hul (z i.rev) (rcd (e i.rev) (τ i.rev)) ∩ rb b = hul (z i) (rcd (e i) (τ i)) ∩ rb b :=
    Fin.forall_fin_two.2 ⟨hsame.symm, hsame⟩
  have htm : ∀ i : Fin 2, tipOf (z i) (rcd (e i) (τ i)) ∈ rb b := Fin.forall_fin_two.2
    ⟨by rw [tip_eq]; exact hmem, by rw [tip_eq, ← htip]; exact hmem⟩
  have hbd : ∀ i, ∃ ε > 0, ∀ t : ℝ, |t| < ε → Tendsto (fun u => g (C.map u) - chi k * C.arg u -
      heights k (-θ i * chi k + m i * period k) 0 u) (𝓝[H] (t : ℂ)) (𝓝 0) := fun i => by
    obtain ⟨δ₁, hδ₁, h1⟩ := hgb i fun h => by
      obtain ⟨w, hw, h1, h2⟩ := mem_closure_iff.1 h _ hob (htm i)
      have h3 : w ∈ hul (z i.rev) (rcd (e i.rev) (τ i.rev)) ∩ rb b := ⟨h1, hw⟩
      rw [hsm i] at h3; exact h2 h3.1
    exact tip_mean hk (Fr.spot i) (Fr.anch i) (θ i) hδ₁ h1
  choose ε₁ hε₁ hbd using hbd
  have hcc : -θ 0 * chi k + m 0 * period k = -θ 1 * chi k + m 1 * period k := by
    have h1 := (hbd 0 0 (by simpa using hε₁ 0)).sub (hbd 1 0 (by simpa using hε₁ 1))
    have h2 : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := N27_1Fin.neBot_H 0
    have h3 := tendsto_nhds_unique (h1.congr fun u => by
      rw [show ∀ x y w : ℝ, x - y - (x - w) = w - y from fun x y w => by ring, heights_sub]) tendsto_const_nhds
    linarith
  obtain ⟨ε₂, hε₂, hprop⟩ := anch_proper (hgr 0) (Fr.anch 0)
  set δ' := min 1 (min (ε₁ 0) ε₂) with hδ'
  have hδ'0 : 0 < δ' := lt_min one_pos (lt_min (hε₁ 0) hε₂)
  obtain ⟨a, d, F, ε, ha, hd, hdδ', hdδ, hε, hF, h2, h3⟩ := Fr.regions hob
    (isCompact_Icc.image_of_continuousOn hcont) (by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; exact hmem
      · exact (harc t ⟨h, ht.2⟩).1) (by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · left; rw [h]
      · exact Or.inr (hAC t ⟨h, ht.2⟩)) hδ'0
  refine ⟨F, ε, hε, hF, fun D' hD'o hAD hD' => ?_⟩
  obtain ⟨h4, h5⟩ := h3 D' hD'
  refine ⟨h5, fun A W Φ hΦ hR hW => ?_⟩
  refine fibre_eq hk Fr.spot Fr.dC Fr.iC Fr.lift (fun h => ?_) ha hd hdδ hD'o hΦ hR h4 htip
    (hAD ⟨τ 0, ⟨le_rfl, hr.le⟩, rfl⟩) hW h2 hBG hgh hCB hδ'0 (min_le_left _ _) hdδ' (fun t ht L hL hLc => ?_)
    (c₀ := -θ 0 * chi k + m 0 * period k) (Fin.forall_fin_two.2 ⟨rfl, hcc⟩) fun t ht => ?_
  · have h6 : (univ : Set ℂ) ⊆ rb b := by rw [← h]; exact subset_closure.trans Fr.sub
    exact NormedSpace.unbounded_univ ℝ ℂ (isBounded_ball.subset h6)
  · refine hprop t (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))) L ?_ hLc
    refine disjoint_left.2 fun w hw h6 => ?_
    have h7 := hL hw
    rw [hB] at h7
    exact h7.2 (Or.inl h6)
  · exact hbd 0 t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))

end IGBlueprint.Lib.N27_3K7
