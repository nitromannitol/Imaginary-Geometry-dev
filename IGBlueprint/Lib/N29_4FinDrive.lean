import IGBlueprint.Lib.N29_4FinExt

/-! # Node 29.4: the continuous driver and the constant integer -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {w : Word} {t T : ℝ≥0} {M q b W e : ℝ} {z : ℂ}

theorem edge_flat (ha : a.valid) (h : a.cap t = 0) (s : Side) : a.edge s t = 0 := by
  obtain ⟨-, h0, -, -, -, hE, -⟩ := n29_3 a ha
  obtain ⟨c, -, hc⟩ := (hE s).2.1
  have h2 := (hE s).1
  rw [hc, Function.comp_apply, h0] at h2
  rw [hc, Function.comp_apply, h, h2]

theorem Ap_flat (ha : a.valid) (h : a.cap t = 0) (e e' : ℝ) : Ap a w t W e = Ap a w t W e' := by
  unfold Ap AA; rw [edge_flat ha h, edge_flat ha h]; ring

theorem Nz_flat (ha : a.valid) (h : a.cap t = 0) (e e' : ℝ) :
    Nz a q w b t W e z = Nz a q w b t W e' z := by
  unfold Nz NN; rw [edge_flat ha h, edge_flat ha h]; ring

theorem VV_cont (ha : a.valid) (hw : w.legal) (i : Ix w) : Continuous fun t => VV a w t i :=
  mark_cont ha (sign_xx hw i)

theorem sum_cont (ha : a.valid) (hw : w.legal) : Continuous fun t => ∑ i, rr w i * VV a w t i :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (VV_cont ha hw i)

theorem Ap_cont (ha : a.valid) (hw : w.legal) {Wb : ℝ≥0 → ℝ} (hW : Continuous Wb) (e : ℝ) :
    Continuous fun t => Ap a w t (Wb t) e := by
  unfold Ap AA
  exact (hW.add ((sum_cont ha hw).div_const _)).add
    ((continuous_const.mul ((edge_cont ha .right).sub (edge_cont ha .left))).div_const _)

theorem Gf_cont (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M) (hz : 50 * M ≤ z.im) :
    ContinuousOn (fun t => Gf a t z) (Iic T) := by
  have hcap : Continuous fun t => (a.cap t : ℝ) := NNReal.continuous_coe.comp (cap_cont ha)
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcap s ε hε
  refine ⟨δ, hδ, fun t ht hts => ?_⟩
  have h1 := h t hts
  rw [Real.dist_eq] at h1
  rw [dist_eq_norm]
  rcases le_total s t with hst | hst
  · exact ((inc_map ha hM0 (fun r hr => hM r (hr.trans ht)) hst hz).trans (le_abs_self _)).trans_lt h1
  · rw [norm_sub_rev]; rw [abs_sub_comm] at h1
    exact ((inc_map ha hM0 (fun r hr => hM r (hr.trans hs)) hst hz).trans (le_abs_self _)).trans_lt h1

theorem Lf_cont (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M) (hz : 50 * M ≤ z.im) :
    ContinuousOn (fun t => Lf a t z) (Iic T) := by
  have hcap : Continuous fun t => (a.cap t : ℝ) := NNReal.continuous_coe.comp (cap_cont ha)
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcap s ε hε
  refine ⟨δ, hδ, fun t ht hts => ?_⟩
  have h1 := h t hts
  rw [Real.dist_eq] at h1
  rw [dist_eq_norm]
  rcases le_total s t with hst | hst
  · exact ((inc_log ha hM0 (fun r hr => hM r (hr.trans ht)) hst hz).trans (le_abs_self _)).trans_lt h1
  · rw [norm_sub_rev]; rw [abs_sub_comm] at h1
    exact ((inc_log ha hM0 (fun r hr => hM r (hr.trans hs)) hst hz).trans (le_abs_self _)).trans_lt h1

theorem Nz_cont (ha : a.valid) (hw : w.legal) (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M)
    (hz : 50 * M ≤ z.im) {Wb : ℝ≥0 → ℝ} (hW : Continuous Wb) (e : ℝ) :
    ContinuousOn (fun t => Nz a q w b t (Wb t) e z) (Iic T) := by
  have hg := Gf_cont ha hM0 hM hz
  have harg : ∀ {u : ℝ≥0 → ℝ}, Continuous u →
      ContinuousOn (fun t => Complex.arg (Gf a t z - u t)) (Iic T) := fun {u} hu t ht => by
    refine ContinuousAt.comp_continuousWithinAt (f := fun t => Gf a t z - u t) (g := Complex.arg)
      (Complex.continuousAt_arg (Or.inr ?_))
      ((hg.sub (Complex.continuous_ofReal.comp hu).continuousOn) t ht)
    have := im_far' ha hM0 (fun s hs => hM s (hs.trans ht)) le_rfl hz
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith
  unfold Nz NN
  refine (continuousOn_const.sub (continuousOn_const.mul ?_)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (Lf_cont ha hM0 hM hz)))
  refine ((continuousOn_const.mul (harg hW)).add ?_).add
    (continuousOn_const.mul ((harg (edge_cont ha .right)).sub (harg (edge_cont ha .left))))
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (harg (VV_cont ha hw i))

section
variable {S : Set ℝ≥0} {Wt et : ℝ≥0 → ℝ} {m : ℝ≥0 → HTest → ℝ}

/-- The formula at high points and at every time. -/
theorem high_formula (ha : a.valid) (hw : w.legal) (hSd : Dense S)
    (hS : ∀ t ∈ S, a.formula q w b t (Wt t) (et t) (m t)) {Wb : ℝ≥0 → ℝ} (hW : Continuous Wb)
    (hWS : ∀ t ∈ S, Wb t = Wt t) (heS : ∀ t ∈ S, 0 < a.cap t → et t = e) (hz : HighCont a m z)
    (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) (hzM : 100 * M ≤ z.im) :
    Mb (m t) z = Nz a q w b t (Wb t) e z := by
  obtain ⟨T', hT', hb⟩ := bound_after ha hM0 hM
  have hcl : t ∈ closure (Iio T' ∩ S) := hSd.open_subset_closure_inter isOpen_Iio hT'
  obtain ⟨T, htT, hTT'⟩ := exists_between hT'
  have hb' : ∀ s ≤ T, ‖a.η s‖ ≤ 2 * M := fun s hs => hb s (hs.trans_lt hTT')
  have hcl : t ∈ closure (Iio T ∩ S) := hSd.open_subset_closure_inter isOpen_Iio htT
  have h1 := hz T (2 * M) (by linarith) hb' (by linarith)
  have h2 := Nz_cont (q := q) (b := b) ha hw (M := 2 * M) (by linarith) hb' (by linarith) hW e
  have hsub : Iio T ∩ S ⊆ Iic T := inter_subset_left.trans Iio_subset_Iic_self
  have heq : ∀ s ∈ Iio T ∩ S, Mb (m s) z = Nz a q w b s (Wb s) e z := by
    rintro s ⟨hs, hsS⟩
    rw [Mb_eq ha (M := 2 * M) (by linarith) (fun r hr => hb' r (hr.trans (le_of_lt hs)))
      (by linarith) (hS s hsS), hWS s hsS]
    rcases eq_or_ne (a.cap s) 0 with h | h
    · exact Nz_flat ha h _ _
    · rw [heS s hsS (pos_iff_ne_zero.2 h)]
  refine le_antisymm ?_ ?_
  · exact ContinuousWithinAt.closure_le (f := fun t => Mb (m t) z)
      (g := fun t => Nz a q w b t (Wb t) e z) hcl ((h1 t htT.le).mono hsub) ((h2 t htT.le).mono hsub)
      fun s hs => (heq s hs).le
  · exact ContinuousWithinAt.closure_le (g := fun t => Mb (m t) z)
      (f := fun t => Nz a q w b t (Wb t) e z) hcl ((h2 t htT.le).mono hsub) ((h1 t htT.le).mono hsub)
      fun s hs => (heq s hs).ge

theorem mem_all (ha : a.valid) (hSd : Dense S)
    (hS : ∀ t ∈ S, a.formula q w b t (Wt t) (et t) (m t)) {Wb : ℝ≥0 → ℝ} (hW : Continuous Wb)
    (hWS : ∀ t ∈ S, Wb t = Wt t) (t : ℝ≥0) : Wb t ∈ Icc (a.edge .left t) (a.edge .right t) := by
  have hcl : IsClosed {t | Wb t ∈ Icc (a.edge .left t) (a.edge .right t)} :=
    (isClosed_le (edge_cont ha .left) hW).inter (isClosed_le hW (edge_cont ha .right))
  have : closure S ⊆ {t | Wb t ∈ Icc (a.edge .left t) (a.edge .right t)} :=
    closure_minimal (fun t ht => by
      show Wb t ∈ Icc (a.edge .left t) (a.edge .right t)
      rw [hWS t ht]; exact (hS t ht).1) hcl
  exact this (hSd t)

/-- No extra mass: the driver is read off from the first coefficient. -/
def W0 (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (m : HTest → ℝ) (t : ℝ≥0) : ℝ :=
  Abar q w b m - (∑ i, rr w i * VV a w t i) / 2

theorem W0_spec (ha : a.valid) (hw : w.legal) (hq : 0 < q) (hSd : Dense S)
    (hS : ∀ t ∈ S, a.formula q w b t (Wt t) (et t) (m t)) (he : ∀ t ∈ S, et t = 0)
    (hc : ∀ k : ℕ, HighCont a m (((k : ℝ) : ℂ) * Complex.I)) :
    Continuous (fun t => W0 a q w b (m t) t) ∧ (∀ t ∈ S, W0 a q w b (m t) t = Wt t) := by
  obtain ⟨-, h2, h3⟩ := Abar_spec ha hw hq hSd hS hc
  refine ⟨h2.sub ((sum_cont ha hw).div_const _), fun t ht => ?_⟩
  unfold W0
  rw [h3 t ht, he t ht]; unfold Ap AA; ring

/-- **The integer is constant** once the capacity is positive. -/
theorem int_const (ha : a.valid) (hw : w.legal) (hq : 0 < q) (hSd : Dense S) {n : ℝ≥0 → ℤ} {p : ℝ}
    (hp : 0 < p) (hS : ∀ t ∈ S, a.formula q w b t (Wt t) (n t * p) (m t))
    (hc : ∀ k : ℕ, HighCont a m (((k : ℝ) : ℂ) * Complex.I)) {Y : ℝ≥0 → ℝ} (hY : Continuous Y)
    (hYS : ∀ t ∈ S, Y t = Wt t) :
    ∃ ν : ℤ, (∀ t ∈ S, 0 < a.cap t → n t = ν) ∧ ∀ t, Abar q w b (m t) = Ap a w t (Y t) (ν * p) := by
  obtain ⟨-, h2, h3⟩ := Abar_spec ha hw hq hSd hS hc
  set U : Set ℝ≥0 := {t | 0 < a.cap t} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (cap_cont ha)
  have hUc : IsPreconnected U :=
    (Set.OrdConnected.mk fun x hx y hy z hz => lt_of_lt_of_le hx (cap_mono ha hz.1)).isPreconnected
  have hwid : ∀ t ∈ U, 0 < a.edge .right t - a.edge .left t := fun t ht =>
    sub_pos.2 ((n29_3 a ha).2.2.2.2.2.2.1 t ht)
  set f : ℝ≥0 → ℝ := fun t => (2 * (Abar q w b (m t) - Y t) - ∑ i, rr w i * VV a w t i) /
    (p * (a.edge .right t - a.edge .left t)) with hf
  have hfc : ContinuousOn f U := by
    refine (((continuous_const.mul (h2.sub hY)).sub (sum_cont ha hw)).continuousOn).div
      ((continuous_const.mul ((edge_cont ha .right).sub (edge_cont ha .left))).continuousOn) ?_
    intro t ht; exact (mul_pos hp (hwid t ht)).ne'
  have hfS : ∀ t ∈ U ∩ S, f t = n t := by
    rintro t ⟨ht, htS⟩
    have := hwid t ht
    simp only [hf]
    rw [div_eq_iff (by positivity), h3 t htS, hYS t htS]
    unfold Ap AA; ring
  -- `f` takes integer values on `U`
  have hZ : ∀ t ∈ U, f t ∈ range ((↑) : ℤ → ℝ) := by
    intro t ht
    have hcl : t ∈ closure (U ∩ S) := hSd.open_subset_closure_inter hUo ht
    have h4 : f t ∈ closure (f '' (U ∩ S)) :=
      ((hfc t ht).mono inter_subset_left).mem_closure_image hcl
    refine (Int.isClosedEmbedding_coe_real.isClosed_range).closure_subset_iff.2 ?_ h4
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨n s, (hfS s hs).symm⟩
  have hconst : ∀ s ∈ U, ∀ t ∈ U, f s = f t := by
    intro s hs t ht
    have h5 : IsPreconnected (f '' U) := hUc.image f hfc
    have h6 : f '' U ⊆ range ((↑) : ℤ → ℝ) := by rintro _ ⟨r, hr, rfl⟩; exact hZ r hr
    have h7 : (f '' U).Subsingleton := by
      have h8 : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
        (countable_range _).isTotallyDisconnected
      exact h8 _ h6 h5
    exact h7 (mem_image_of_mem f hs) (mem_image_of_mem f ht)
  rcases U.eq_empty_or_nonempty with hE | ⟨t₀, ht₀⟩
  · have h0 : ∀ t, a.cap t = 0 := fun t => by
      by_contra h
      have : t ∈ U := pos_iff_ne_zero.2 h
      rw [hE] at this; exact this
    refine ⟨0, fun t _ ht => absurd ht (by rw [h0]; exact lt_irrefl _), fun t => ?_⟩
    have h9 : EqOn (fun t => Abar q w b (m t)) (fun t => Ap a w t (Y t) ((0 : ℤ) * p)) S := fun t ht => by
      simp only [h3 t ht, hYS t ht]; exact Ap_flat ha (h0 t) _ _
    exact congrFun (h2.ext_on hSd (Ap_cont ha hw hY _) h9) t
  · obtain ⟨ν, hν⟩ := hZ t₀ ht₀
    have hn : ∀ t ∈ S, 0 < a.cap t → n t = ν := fun t htS ht => by
      have h1 := hfS t ⟨ht, htS⟩
      rw [hconst t ht t₀ ht₀, ← hν] at h1
      exact_mod_cast h1.symm
    refine ⟨ν, hn, fun t => ?_⟩
    have h9 : EqOn (fun t => Abar q w b (m t)) (fun t => Ap a w t (Y t) (ν * p)) S := fun t ht => by
      simp only [h3 t ht, hYS t ht]
      rcases eq_or_ne (a.cap t) 0 with h | h
      · exact Ap_flat ha h _ _
      · rw [hn t ht (pos_iff_ne_zero.2 h)]
    exact congrFun (h2.ext_on hSd (Ap_cont ha hw hY _) h9) t

end

end IGBlueprint.Lib.N29_4Fin
