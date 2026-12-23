import IGBlueprint.Lib.N48_2FinSce
import IGBlueprint.Lib.N48_3FinKrm

/-!
# Node 48.2: the position and the index of the two new banks are determined by the charts

`Rsp`: the position `W` and the index `n` in terms of the map `b` between the two disks and its argument `α`. `Rsp.uniq`: they are unique.
`resp_of`: the mean of `twoNewBanks` holds with such a pair. `Tw.resp`: the scene.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (prj arl)

/-- **The position and the index** read from the map `b` and the argument `α`. -/
structure Rsp (b : ℂ → ℂ) (α : ℂ → ℝ) (x y : ℝ) (i : ℤ) (W : ℝ) (n : ℤ) : Prop where
  mem : W ∈ Icc x y
  sgn : ∀ t ∈ Ioo x y, ∀ s : ℝ, Tendsto b (𝓝[H] (t : ℂ)) (𝓝[H] (s : ℂ)) → (t < W → s < 0) ∧ (W < t → 0 < s)
  trn : ∀ t ∈ Ioo x y, Tendsto α (𝓝[H] (t : ℂ)) (𝓝 (((i - n : ℤ) : ℝ) * (2 * π)))
  flat : x = y → n = 0

theorem Rsp.uniq {b : ℂ → ℂ} {α : ℂ → ℝ} {x y : ℝ} {i : ℤ} {W W' : ℝ} {n n' : ℤ} (hb : Along b (Ioo x y)) (h : Rsp b α x y i W n)
    (h' : Rsp b α x y i W' n') : W = W' ∧ n = n' := by
  obtain ⟨p, a, -, -, -, hp⟩ := exists_ivl hb
  have key : ∀ {V V' : ℝ} {n n' : ℤ}, Rsp b α x y i V n → Rsp b α x y i V' n' → ¬ V < V' := fun {V V' _ _} k k' hlt => by
    obtain ⟨t, h1, h2⟩ := exists_between hlt
    have ht : t ∈ Ioo x y := ⟨k.mem.1.trans_lt h1, h2.trans_le k'.mem.2⟩
    exact absurd ((k'.sgn t ht _ (hp t ht).1).1 h2) (not_lt.2 ((k.sgn t ht _ (hp t ht).1).2 h1).le)
  refine ⟨le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h')), ?_⟩
  rcases (h.mem.1.trans h.mem.2).eq_or_lt with e | hlt
  · rw [h.flat e, h'.flat e]
  · obtain ⟨t, ht⟩ := exists_between hlt
    have := N43_5Fin.Two.neBot t
    have h1 := tendsto_nhds_unique (h.trn t ht) (h'.trn t ht)
    have h2 : ((i - n : ℤ) : ℝ) = ((i - n' : ℤ) : ℝ) := mul_right_cancel₀ (by positivity) h1
    have h3 : i - n = i - n' := by exact_mod_cast h2
    omega

/-- **The mean with a position and an index read from the charts.** -/
theorem resp_of {K : ℝ} (hχ : 0 < chi (dual K)) {x y : ℝ} {S₁ : Set ℂ} {M₁ : HField} (B₁ : Bnd K S₁ M₁) {b : ℂ → ℂ} {α : ℂ → ℝ}
    (hb : Along b (Ioo x y)) (hα : Lift H b α) (hS : ∀ w ∈ H, b w ∈ H \ S₁) (i : ℤ) {f : ℂ → ℝ}
    (heq : ∀ w ∈ H, f w = hvalue M₁ (b w) - chi (dual K) * α w + i * period (dual K)) {W : ℝ} {n : ℤ} (hW : W ∈ Icc x y)
    (hf : ∀ w ∈ H, f w = (twoNewBanks K x y W n).mean w)
    (hs : ∀ t ∈ Ioo x y, ∀ s : ℝ, Tendsto b (𝓝[H] (t : ℂ)) (𝓝[H] (s : ℂ)) → (t < W → s < 0) ∧ (W < t → 0 < s)) :
    ∃ n' : ℤ, Rsp b α x y i W n' ∧ ∀ w ∈ H, f w = (twoNewBanks K x y W n').mean w := by
  rcases (hW.1.trans hW.2).eq_or_lt with e | hlt
  · subst e
    refine ⟨0, ⟨hW, hs, fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl _), fun _ => rfl⟩, fun w hw => ?_⟩
    rw [hf w hw, N48_3Fin.banks_mean hW.1 hW.2 n hw, N48_3Fin.banks_mean hW.1 hW.2 0 hw]
    unfold N48_3Fin.bk
    push_cast; ring
  refine ⟨n, ⟨hW, hs, ?_, fun e => absurd e hlt.ne⟩, hf⟩
  obtain ⟨p, a, ha, -, -, hp⟩ := exists_ivl hb
  obtain ⟨m, hm⟩ := lift_turn hα ha
  have h1 : ∀ t ∈ Ioo x y, Tendsto α (𝓝[H] (t : ℂ)) (𝓝 (m * (2 * π))) := fun t ht => by
    have h2 := (hp t ht).2.add_const (m * (2 * π))
    rw [zero_add] at h2
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hm w hw).symm)
  suffices h2 : m = i - n by intro t ht; rw [← h2]; exact h1 t ht
  -- a point of the interval other than `W`
  obtain ⟨t, ht, htW⟩ : ∃ t ∈ Ioo x y, t ≠ W := by
    obtain ⟨t, ht⟩ := exists_between hlt
    obtain ⟨t', ht'⟩ := exists_between ht.1
    by_cases h : t = W
    · exact ⟨t', ⟨ht'.1, ht'.2.trans ht.2⟩, by rw [← h]; exact ht'.2.ne⟩
    · exact ⟨t, ht, h⟩
  have := N43_5Fin.Two.neBot t
  have h3 := hs t ht _ (hp t ht).1
  have hs0 : p t ≠ 0 ∧ (p t < 0 ↔ t < W) := by
    rcases lt_or_gt_of_ne htW with h | h
    · exact ⟨(h3.1 h).ne, iff_of_true (h3.1 h) h⟩
    · exact ⟨(h3.2 h).ne', iff_of_false (not_lt.2 (h3.2 h).le) (not_lt.2 h.le)⟩
  have h4 : Tendsto (fun w => hvalue M₁ (b w)) (𝓝[H] (t : ℂ)) (𝓝 (if p t < 0 then lam K else -lam K)) := by
    obtain ⟨δ, hδ, h1⟩ := cover_fin hb.diff hb.inj hb.maps (hb.bank t ht) ((hp t ht).1.mono_right nhdsWithin_le_nhds) one_pos
    exact (B₁.at' hs0.1 hδ fun v hv hvy => by
      obtain ⟨w, hw', -, he⟩ := h1 v hv hvy
      rw [← he]; exact hS w hw').comp (hp t ht).1
  have h5 := (h4.sub ((h1 t ht).const_mul (chi (dual K)))).add_const (i * period (dual K))
  have h6 := (N25_6Fin.mean_spec (valid_banks K x y W n)).2.2 t (fun h => by
    have : t ∈ ({x, W, y} : Finset ℝ) := h
    simp [ht.1.ne', htW, ht.2.ne] at this)
  have h7 : Tendsto f (𝓝[H] (t : ℂ)) (𝓝 ((twoNewBanks K x y W n).value t)) :=
    h6.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hf w hw).symm)
  have h8 := tendsto_nhds_unique h7 (h5.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (heq w hw).symm))
  have e : (twoNewBanks K x y W n).value t = (if t < W then lam K else -lam K) + n * period (dual K) := by
    simp only [twoNewBanks, not_lt.2 ht.1.le, not_lt.2 ht.2.le, ite_false]
  rw [e] at h8
  simp only [hs0.2] at h8
  have h9 : ((i - n : ℤ) : ℝ) * (2 * π * chi (dual K)) = (m : ℝ) * (2 * π * chi (dual K)) := by
    unfold period at h8
    push_cast
    linarith
  have h10 := mul_right_cancel₀ (by positivity) h9
  exact_mod_cast h10.symm

namespace Tw
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m : ℕ} {l l' : Lens} {B : Curve} {ℓ : ℂ}
variable (S : Tw k q u L R L' R' c c' i m l l' B ℓ)
include S

/-- **The mean in the scene**, with the position and the index read from the charts. -/
theorem resp {K : ℝ} (hK : 0 < K) (hk : k = dual K) (hχ : 0 < chi (dual K)) (hv : (1 + crit K) * lam K = -lam K + π * chi (dual K)) {O : Set ℂ}
    (hOo : IsOpen O)
    (hO : ∀ x ∈ points (l.window (q i)), x ∈ O ↔ x ∈ points (c.openSide (q m) .left) ∨ x ∈ points (c.openSide (q m) .right))
    {M : PlaneField} (hM : HarmonicDist M O) {c₁ : ℝ} (j : ℤ) (hc : c₁ = j * period k + π * chi k)
    (B₀ : Bnd K (Sx l (q i) O) (l.unsigned k (q i) M)) (B₁ : Bnd K (Sx l' (q m) O) (l'.unsigned k (q m) (shift M c₁))) :
    ∃ (W : ℝ) (n : ℤ), Rsp (Bb l l' (q i) (q m) (B.byLabel ℓ)) (fun w => At l (B.byLabel ℓ) w - arl l' (Bb l l' (q i) (q m) (B.byLabel ℓ) w))
        ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) (-j - 1) W n ∧
      ∀ w ∈ H, hvalue M (Ps l (q i) (B.byLabel ℓ) w) + Bt k l (B.byLabel ℓ) w =
        (twoNewBanks K ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) W n).mean w := by
  obtain ⟨W, n, h1, h2, h3⟩ := S.mean hK hk hv hOo hO hM j hc B₀ B₁
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by norm_num) hK
  have hbO : ∀ w ∈ H, prj l' (q m) (Bb l l' (q i) (q m) (B.byLabel ℓ) w) ∈ O := fun w hw => by
    rw [S.bb_prj hw]; exact S.toSc.dom_off hO ⟨w, hw, rfl⟩
  obtain ⟨n', h4, h5⟩ := resp_of hχ B₁ S.along S.bb_lift (fun w hw => mem_sx.2 ⟨S.bb_mem hw, hbO w hw⟩) (-j - 1)
    (f := fun w => hvalue M (Ps l (q i) (B.byLabel ℓ) w) + Bt k l (B.byLabel ℓ) w) (fun w hw => by
      rw [uns_val hk0 S.val' S.prj_inj' hOo hM c₁ (S.bb_mem hw) (hbO w hw), S.bb_prj hw, hc, ← hk]
      unfold Bt period
      push_cast; ring) h1 h2 h3
  exact ⟨W, n', h4, h5⟩

end Tw

/-- **The domain is determined** by the disk and the past of the mark. -/
theorem dm_det {k k' : ℝ} {q : ℕ → ℂ} {u u' : ℂ} {L R L₁ R₁ : ℕ → Ray} {c c₁ : Contour} {i m : ℕ} {l : Lens} {B B₁ : Curve} {ℓ ℓ₁ : ℂ}
    (S : Sc k q u L R c i m l B ℓ) (S₁ : Sc k' q u' L₁ R₁ c₁ i m l B₁ ℓ₁)
    (h : points (c.openSide (q m) .left) = points (c₁.openSide (q m) .left)) : Dm l (q i) (B.byLabel ℓ) = Dm l (q i) (B₁.byLabel ℓ₁) := by
  have near : ∀ {A : Curve}, Cut A → ∀ᶠ v in 𝓝[H] (0 : ℂ), localCoord (l.chartAt (q i)) v ∈ Dm l (q i) A := fun {A} hA => by
    obtain ⟨r, hr, h1⟩ := (N29_4Fin.hull hA.valid 1).exists_subset_ball
    have h2 : ∀ᶠ v in 𝓝[H] (0 : ℂ), ‖v‖ < r⁻¹ := by
      have : ∀ᶠ v in 𝓝 (0 : ℂ), ‖v‖ < r⁻¹ := by
        have := Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hr)
        filter_upwards [this] with v hv using mem_ball_zero_iff.1 hv
      exact this.filter_mono nhdsWithin_le_nhds
    filter_upwards [h2, self_mem_nhdsWithin] with v h3 h4
    have h5 : -v⁻¹ ∈ Ex A := by
      rw [hA.ex]
      refine ⟨inv_H h4, fun h6 => ?_⟩
      have h7 := mem_ball_zero_iff.1 (h1 h6)
      rw [norm_neg, norm_inv] at h7
      have h8 : 0 < ‖v‖ := norm_pos_iff.2 (N43_5Fin.ne_zero_of_H h4)
      exact absurd ((inv_lt_comm₀ h8 hr).1 h7) (not_lt.2 h3.le)
    obtain ⟨w, hw, he⟩ := hA.conf.2.surjOn h5
    refine ⟨w, hw, ?_⟩
    show localCoord _ (Jc A w) = _
    rw [Jc, he, inv_neg, inv_inv, neg_neg]
  have hne : (𝓝[H] (0 : ℂ)).NeBot := by simpa using N43_5Fin.Two.neBot (0 : ℝ)
  obtain ⟨v, h1, h2⟩ := ((near S.cut).and (near S₁.cut)).exists
  obtain ⟨x, hx, h3⟩ := S.dom_comp
  obtain ⟨y, hy, h4⟩ := S₁.dom_comp
  rw [← h] at h4
  rw [h3] at h1 ⊢
  rw [h4] at h2 ⊢
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

end IGBlueprint.Lib.N48_2Fin
