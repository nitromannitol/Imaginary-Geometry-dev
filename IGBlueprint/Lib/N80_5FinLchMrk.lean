import IGBlueprint.Lib.N80_5FinLchCut
import IGBlueprint.Lib.N80_5FinGltStp

/-!
# Node 80.5, `LiftChoice`: the force mark of a grown cut is close to a passive separator

`strip_marks`: the two arcs between the marks of a grown cut read the two arms of the old strip.
`dense`: hence between the force mark and a passive separator each interval contains an old point.
`gap_close`: old points contract, so the distance is at most `2π exp (-(J.time - I.time)/2)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

variable {I J : AnnularCut} {e : PlaneRay} {Θ Θ' : ℂ → ℂ} {θ θ' : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ}

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
  (hJ : J.marked) (S' : StripC J e Θ' θ') {t : ℝ≥0} (ht : J.time = I.time + t)
include hI he hst S hJ S' ht

/-- The arcs between the marks of the new cut read the arms of the old strip. -/
theorem strip_marks (hIs : I.separated) {w x : ℝ} (hθ : θ I.driver = e.w I.time) (hw : e.w I.time = w) (hθf : θ I.force = w - x)
    (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t) (hgr : I.grownAlong C J) :
    (∀ u ∈ Icc (θ' J.force) ((e.inward I.time).W t), (∃ s ∈ Icc (w - x) w, N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = (s : ℂ)) ∨
      ∃ v ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = Θ (value (C.run v))) ∧
    ∀ u ∈ Icc ((e.inward I.time).W t - 2 * π) (θ' J.force),
      (∃ s ∈ Icc (w - 2 * π) (w - x), N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = (s : ℂ)) ∨
      ∃ v ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) = Θ (value (C.run v)) - 2 * π := by
  have hm := hI.2.2.2.1
  obtain ⟨Φ, hc, hΦ, -, hd, hl, hr⟩ := hgr
  have hg := glue hI he hst S hJ S' ht hθ hC h1 hθ' hc hΦ hd
  have hread := fun (y : ℝ) (z : ℂ) hz hl => read_edge he S hJ S' (y := y) (z := z) (fun w hw => (hΦ w hw).1) hg hz hl
  have h0m : ∀ s : ℝ, ((s : ℂ) * Complex.I).re ∈ Ico 0 I.modulus := fun s => by simpa using hm
  have h2π : fullTurn = 2 * π := rfl
  have hJf := hJ.2.2.2.2.2.2.1
  have surj : ∀ a b : ℝ, a ≤ b → ∀ u ∈ Icc (θ' b) (θ' a), ∃ y ∈ Icc a b, θ' y = u := fun a b hab u hu =>
    intermediate_value_Icc' hab S'.contθ.continuousOn hu
  have hend : θ' (J.driver + fullTurn) = (e.inward I.time).W t - 2 * π := by rw [h2π, S'.perθ, hθ']
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := surj J.driver J.force (by linarith [hJf.1]) u (by rw [hθ']; exact hu)
    obtain ⟨z, hz, hz'⟩ := hl y hy
    rcases arm_left hC.start hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [uIcc_of_ge (by linarith [hIs.1])] at hs
      refine Or.inl ⟨θ s, ⟨?_, ?_⟩, (hread y _ (h0m s) hz').trans (S.edge s)⟩
      · rw [← hθf]; exact S.anti.antitone hs.2
      · rw [← hw, ← hθ]; exact S.anti.antitone hs.1
    · exact Or.inr ⟨u, hu, hread y _ (hC.mem hm hu).1 hz'⟩
  · obtain ⟨y, hy, rfl⟩ := surj J.force (J.driver + fullTurn) (by linarith [hJf.2]) u (by rw [hend]; exact hu)
    obtain ⟨z, hz, hz'⟩ := hr y hy
    rcases arm_right hC.start (fun u hu => (hC.mem hm hu).2) hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [uIcc_of_le (by linarith [hIs.2])] at hs
      refine Or.inl ⟨θ s, ⟨?_, ?_⟩, (hread y _ (h0m s) hz').trans (S.edge s)⟩
      · rw [← hw, ← hθ, ← S.perθ]; exact S.anti.antitone hs.2
      · rw [← hθf]; exact S.anti.antitone hs.1
    · refine Or.inr ⟨u, hu, (hread y _ ?_ hz').trans (S.per _ (hC.mem hm hu).1)⟩
      simpa using (hC.mem hm hu).1

/-- **Between the force mark and a passive separator each interval contains an old point.** -/
theorem dense (hIs : I.separated) {w x : ℝ} (hθ : θ I.driver = e.w I.time) (hw : e.w I.time = w) (hθf : θ I.force = w - x)
    (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t) (hgr : I.grownAlong C J)
    (hp : e.passiveTo (I.time + t)) (hX : e.X (I.time + t) ∈ Icc 0 fullTurn) {F F' : ℝ} (hF : F < F')
    (h : ∀ u ∈ Icc F F', u ∈ Ioo ((e.inward I.time).W t - e.X (I.time + t)) (θ' J.force) ∨
      u ∈ Ioo (θ' J.force) ((e.inward I.time).W t - e.X (I.time + t))) :
    ∃ u ∈ Icc F F', ∃ x', e.oldPoint I.time (I.time + t) x' (u + 2 * π - (e.inward I.time).W t) := by
  have hA := N28_1Fin.inward_allGen he I.time
  obtain ⟨m1, m2⟩ := strip_marks hI he hst S hJ S' ht hIs hθ hw hθf hC h1 hθ' hgr
  have h2π : fullTurn = 2 * π := rfl
  rw [h2π] at hX
  have hf0 : θ' J.force ≤ (e.inward I.time).W t := by
    rw [← hθ']; exact S'.anti.antitone (by linarith [hJ.2.2.2.2.2.2.1.1])
  have hf1 : (e.inward I.time).W t - 2 * π ≤ θ' J.force := by
    rw [← hθ', ← S'.perθ]; exact S'.anti.antitone (by linarith [hJ.2.2.2.2.2.2.1.2])
  have htip : ∀ a ≤ t, ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverTip (e.inward I.time).W a = Θ (value (C.run u)) := by
    intro v hv
    have h3 : (v : ℝ) ∈ Icc (σ 0) (σ 1) := by rw [hC.zero, h1]; exact ⟨v.2, NNReal.coe_le_coe.2 hv⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc zero_le_one hC.cont h3
    have h4 := hC.lift_eq hI he hst S hθ hu
    rw [huv, Real.toNNReal_coe] at h4
    exact ⟨u, hu, h4⟩
  have hdeck : ∀ u : ℝ, N23_1.radialCoverInv (e.inward I.time).W t ((u + 2 * π : ℝ) : ℂ) =
      N23_1.radialCoverInv (e.inward I.time).W t (u : ℂ) + 2 * π := fun u => by
    have h3 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 (u : ℂ) 1
    rw [Int.cast_one, mul_one] at h3
    rw [← h3]; push_cast; rfl
  have hcut : e.cut (I.time + t) = 2 * π - e.X (I.time + t) := rfl
  by_contra hcon
  push Not at hcon
  have hside : (∀ u ∈ Icc F F', u ∈ Ioo ((e.inward I.time).W t - e.X (I.time + t)) (θ' J.force)) ∨
      ∀ u ∈ Icc F F', u ∈ Ioo (θ' J.force) ((e.inward I.time).W t - e.X (I.time + t)) := by
    rcases h F ⟨le_rfl, hF.le⟩ with h3 | h3
    · refine Or.inl fun u hu => (h u hu).resolve_right fun h4 => ?_
      linarith [h3.1, h3.2, h4.1, h4.2]
    · refine Or.inr fun u hu => (h u hu).resolve_left fun h4 => ?_
      linarith [h3.1, h3.2, h4.1, h4.2]
  rcases hside with hs | hs
  · refine no_interval hI he hst S hC t (w := w) (x := x) hF (fun u hu => ?_) fun u hu => m2 u ⟨by linarith [(hs u hu).1, hX.2], (hs u hu).2.le⟩
    have h3 := hs u hu
    rcases arc he hp (T := t) (y := u + 2 * π) ⟨by linarith [h3.1, hX.2], by linarith [h3.2]⟩ (by rw [hcut]; linarith [h3.1] |> fun h => ne_of_gt h) (by rw [h2π]; exact hX) with
      ⟨x', -, h4, -⟩ | ⟨h4, -⟩ | ⟨-, a, ha, h4⟩
    · exact absurd h4 (hcon u hu x')
    · rw [hcut] at h4; linarith [h3.1]
    · rw [hdeck] at h4
      obtain ⟨v, hv, h5⟩ := htip a ha
      exact Or.inr ⟨v, hv, (add_right_cancel h4).trans h5⟩
  · refine no_interval hI he hst S hC t (w := w) (x := x) hF (fun u hu => m1 u ⟨(hs u hu).1.le, by linarith [(hs u hu).2, hX.1]⟩) fun u hu => ?_
    have h3 := hs u hu
    have hne : u + 2 * π - (e.inward I.time).W t < e.cut (I.time + t) := by rw [hcut]; linarith [h3.2]
    by_cases h0 : u + 2 * π - (e.inward I.time).W t = 0
    · refine m2 u ⟨by linarith, ?_⟩ |>.elim (fun h => Or.inl h) fun h => Or.inr h
      linarith [h3.1]
    rcases arc he hp (T := t) (y := u + 2 * π) ⟨lt_of_le_of_ne (by linarith [h3.1]) (Ne.symm h0), by linarith [h3.2, hX.1]⟩ hne.ne (by rw [h2π]; exact hX) with
      ⟨x', -, h4, -⟩ | ⟨-, a, ha, h4⟩ | ⟨h4, -⟩
    · exact absurd h4 (hcon u hu x')
    · rw [hdeck] at h4
      obtain ⟨v, hv, h5⟩ := htip a ha
      exact Or.inr ⟨v, hv, by rw [← h5, ← h4]; ring⟩
    · linarith

/-- **The force mark is close to a passive separator.** -/
theorem close (hIs : I.separated) {w x : ℝ} (hθ : θ I.driver = e.w I.time) (hw : e.w I.time = w) (hθf : θ I.force = w - x)
    (hC : Piece I e C σ) (h1 : σ 1 = t) (hθ' : θ' J.driver = (e.inward I.time).W t) (hgr : I.grownAlong C J)
    (hp : e.passiveTo (I.time + t)) (hX : e.X (I.time + t) ∈ Icc 0 fullTurn) :
    Real.exp t * (θ' J.force - ((e.inward I.time).W t - e.X (I.time + t))) ^ 2 ≤ (2 * π) ^ 2 := by
  set V := θ' J.force with hV
  set c := (e.inward I.time).W t - e.X (I.time + t) with hc
  have hD : ∀ F F' : ℝ, F < F' → (∀ u ∈ Icc F F', u ∈ Ioo c V ∨ u ∈ Ioo V c) → ∃ u ∈ Icc F F', ∃ x',
      e.oldPoint I.time (I.time + t) x' (u + 2 * π - (e.inward I.time).W t) := fun F F' hF h =>
    dense hI he hst S hJ S' ht hIs hθ hw hθf hC h1 hθ' hgr hp hX hF h
  -- the ends
  have key : ∀ p q : ℝ, p < q → (∀ u ∈ Ioo p q, u ∈ Ioo c V ∨ u ∈ Ioo V c) → Real.exp t * (q - p) ^ 2 ≤ (2 * π) ^ 2 := by
    intro p q hpq hin
    have hlim : Tendsto (fun δ : ℝ => Real.exp t * ((q - p) * (1 - 4 * δ)) ^ 2) (𝓝[>] 0) (𝓝 (Real.exp t * ((q - p) * (1 - 4 * 0)) ^ 2)) :=
      ((by fun_prop : Continuous fun δ : ℝ => Real.exp t * ((q - p) * (1 - 4 * δ)) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero, sub_zero, mul_one] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with δ hδ
    have hD0 : 0 < q - p := sub_pos.2 hpq
    have hδ1 : 0 < (q - p) * δ := mul_pos hD0 hδ.1
    have hδ2 : (q - p) * δ < (q - p) * (1 / 4) := mul_lt_mul_of_pos_left hδ.2 hD0
    obtain ⟨u1, hu1, x1, g1, a1, b1, c1⟩ := hD (p + (q - p) * δ) (p + 2 * ((q - p) * δ)) (by linarith) fun u hu => hin u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨u2, hu2, x2, g2, a2, b2, c2⟩ := hD (q - 2 * ((q - p) * δ)) (q - (q - p) * δ) (by linarith) fun u hu => hin u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h3 := N21_3.old_path_contract (e := e) (by linarith [t.2] : I.time ≤ I.time + t) c1 c2
    have e1 : g2 (I.time + t) - g1 (I.time + t) = u2 - u1 := by linarith
    have e2 : g2 I.time - g1 I.time = x2 - x1 := by linarith
    rw [e1, e2, Real.exp_add, mul_assoc] at h3
    have h4 := le_of_mul_le_mul_left h3 (Real.exp_pos _)
    have i1 := (c1 I.time ⟨le_rfl, by linarith [t.2]⟩).1
    have i2 := (c2 I.time ⟨le_rfl, by linarith [t.2]⟩).1
    rw [a1] at i1; rw [a2] at i2
    unfold fullTurn at i1 i2
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (h4.trans (sq_le_sq' (by linarith [i1.1, i1.2, i2.1, i2.2]) (by linarith [i1.1, i1.2, i2.1, i2.2])))
    refine pow_le_pow_left₀ (mul_nonneg hD0.le (by linarith [hδ.2])) ?_ 2
    have : (q - p) * (1 - 4 * δ) = q - p - 4 * ((q - p) * δ) := by ring
    linarith [hu1.2, hu2.1]
  rcases lt_trichotomy c V with h | h | h
  · exact key c V h fun u hu => Or.inl hu
  · rw [h, sub_self]; simp; positivity
  · have := key V c h fun u hu => Or.inr hu
    rwa [show (V - c) ^ 2 = (c - V) ^ 2 by ring]

end

end IGBlueprint.Lib.N80_5FinLch
