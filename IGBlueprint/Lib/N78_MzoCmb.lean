import IGBlueprint.Lib.N78_MzoOut
import IGBlueprint.Lib.N78_MzoTai

/-!
# Node 78.1, `PoleFarStep`: the integer of a run, from the past up to one late time

`path_bank`: the path of the ray from the time `t₁` to `q` and the bank turn by the same angle, seen from outside. `run_bank`: near the point `x₁` of a run
the argument of the chart and the argument along the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N78_Mvr IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Bk Times bk_sub exists_loc Ar)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_disk)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f gL ζ : ℂ → ℂ} {Zb T : ℝ → ℝ} {e : PlaneRay} {q s t a b x₁ Z₀ : ℝ} {d : Side} {r : ℝ → ℝ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ}
  {σ : ℂ × ℝ → ℝ}

/-- **The path and the bank.** -/
theorem path_bank (he : Fine e) (hR : Reads hWin z γ e q) (hT : Times e q T) (h0 : Z₀ ∈ Bk d e q) (hσ : Sig e q Z₀ σ) {t₁ : ℝ} (ht : t₁ < q)
    (hc : ContinuousOn (N43_1Fin.pos hWin z γ) (Icc t₁ q)) {Z₁ : ℝ} (h1 : Z₁ ∈ Jb e q Z₀) (e1 : Fe e q Z₁ + z = N43_1Fin.pos hWin z γ t₁) :
    ∃ α : ℝ × ℂ → ℝ, ContinuousOn α (Icc t₁ q ×ˢ QH) ∧ (∀ x ∈ Icc t₁ q ×ˢ QH, ArgOf (α x) (N43_1Fin.pos hWin z γ x.1 - (Fe e q x.2 + z))) ∧
      ∀ y ∈ QH, α (q, y) - α (t₁, y) = σ (y, -e.U q) - σ (y, Z₁) := by
  have hpt : ∀ v ≤ q, N43_1Fin.pos hWin z γ v = e.η v + z := fun v hv => pos_plane he hR hv
  have hFc : ContinuousOn (Fe e q) QH := (Complex.continuous_exp.comp_continuousOn (Psi_diff he.gen q).continuousOn)
  obtain ⟨α, a1, a2⟩ := exists_lift (O := Ioo t₁ q ×ˢ QH) (S := Icc t₁ q ×ˢ QH) (g := fun x => N43_1Fin.pos hWin z γ x.1 - (Fe e q x.2 + z))
    ((convex_Ioo _ _).prod N29_7Fin.convex_H) (isOpen_Ioo.prod H_open) ((nonempty_Ioo.2 ht).prod N29_7Fin.H_nonempty)
    (prod_mono Ioo_subset_Icc_self le_rfl) (by rw [closure_prod_eq, closure_Ioo ht.ne]; exact prod_mono le_rfl subset_closure)
    ((hc.comp continuousOn_fst fun x hx => hx.1).sub ((hFc.comp continuousOn_snd fun x hx => hx.2).add continuousOn_const)) (by
      rintro ⟨v, y⟩ ⟨hv, hy⟩ h2
      have h3 : N43_1Fin.pos hWin z γ v = Fe e q y + z := sub_eq_zero.1 h2
      rw [hpt v hv.2] at h3
      exact N27_1Fin.exp_new he (t := q) hy (by have h4 : Fe e q y = e.η v := (add_right_cancel h3).symm
                                                unfold Fe at h4; rw [h4]; exact Or.inr ⟨v, hv.2, rfl⟩))
  refine ⟨α, a1, a2, ?_⟩
  obtain ⟨R₁, hR₁⟩ := past_bdd he hR le_rfl
  obtain ⟨R₂, hR₂⟩ := (N28_1Fin.isCompact_trace he.gen q).isBounded.exists_norm_le
  refine two_paths (S := QH) N29_7Fin.convex_H.isPreconnected (F := fun y => Fe e q y + z) (fun R => fe_far he z R) (I := Icc t₁ q) (J := Jb e q Z₀)
    isPreconnected_Icc isPreconnected_uIcc (p := N43_1Fin.pos hWin z γ) (r := fun Z : ℝ => Fe e q Z + z) hc ((fe_real_cont he hT h0).add continuousOn_const)
    (R := max R₁ (R₂ + ‖z‖)) (fun v hv => (hR₁ v hv.2).trans (le_max_left _ _))
    (fun Z hZ => (norm_add_le _ _).trans ((by linarith [hR₂ _ (fe_old he hT h0 hZ)] : _ ≤ R₂ + ‖z‖).trans (le_max_right _ _)))
    (a := α) (b := fun x => σ (x.2, x.1)) a1 (hσ.cont.comp (f := fun x : ℝ × ℂ => (x.2, x.1)) (by fun_prop) fun x hx => do_up he hT h0 hx.2 hx.1)
    a2 (fun x hx => ?_) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ h1 tip_mem e1.symm ?_
  · rw [add_sub_add_right_eq_sub]; exact hσ.arg _ (do_up he hT h0 hx.2 hx.1)
  · show _ = Fe e q ((-e.U q : ℝ) : ℂ) + z
    rw [fe_tip he, hpt q le_rfl]

/-- **The run and the bank.** The integer `n` of the chart at `x₁` is that of `sec_near`; `c` is the one of `Near`. -/
theorem run_bank (he : Fine e) (hT : Times e q T) (h : Cht z γ f s t) (hL : Sec f s t A Λ) (hf : Frm f z e q a b gL ζ Zb)
    (hs : Ioo a b ⊆ Ioo s t) (hb : ∀ x ∈ Ioo a b, Zb x ∈ Bk d e q) (hx : x₁ ∈ Ioo a b) (h0 : Z₀ ∈ Bk d e q) (hσ : Sig e q Z₀ σ)
    (h1 : Zb x₁ ∈ Jo e q Z₀) (h01 : T Z₀ < T (Zb x₁)) {c : ℤ} (hc : Near e q Z₀ T σ c (Zb x₁)) (hfx : ∀ u ∈ QH, f u ≠ f x₁) :
    ∃ n : ℤ, (∀ᶠ y in 𝓝[QH] (x₁ : ℂ), Dg A e q gL ζ n y) ∧
      ∀ u ∈ QH, Λ ((x₁ : ℂ), u) + ((x₁ : ℂ) - u).arg = σ (ζ u, Zb x₁) + ((n - d.select 0 1 - c : ℤ) : ℝ) * (2 * π) := by
  obtain ⟨ρ, hLo⟩ := exists_loc he hT (hb x₁ hx)
  obtain ⟨δ, hD⟩ := exists_disk hf hx hLo.rpos
  obtain ⟨n, hpair, hdiag⟩ := sec_near hL he hf hs hLo hD
  have hδ := hD.pos
  have h11 : x₁ ∈ Ioo (x₁ - δ) (x₁ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨n, dg_ev hdiag h11, ?_⟩
  have hval : ∀ x ∈ Ioo a b, Fe e q (Zb x) + z = f x := fun x hx' => by
    rw [fe_bank he hT (hb x hx'), bank_eta he hf hT hx' (hb x hx')]; ring
  have hvalu : ∀ u ∈ QH, Fe e q (ζ u) + z = f u := fun u hu => by
    unfold Fe; rw [hf.eq u hu, hf.ge u hu]; ring
  have him : ∀ u ∈ QH, ((x₁ : ℂ) - u).im < 0 := fun u hu => by
    have : 0 < u.im := hu
    rw [Complex.sub_im, Complex.ofReal_im]; linarith
  have hDm : ∀ u ∈ QH, ((x₁ : ℂ), u) ∈ Dm f s t := fun u hu => Or.inr ⟨cl_real (hs hx), Or.inl hu, (hfx u hu).symm⟩
  obtain ⟨i, hi⟩ := arg_const (S := QH) N29_7Fin.convex_H.isPreconnected (x := fun u => Λ ((x₁ : ℂ), u) + ((x₁ : ℂ) - u).arg) (y := fun u => σ (ζ u, Zb x₁))
    (z := fun u => f x₁ - f u)
    (by
      refine ContinuousOn.add (hL.cont.comp (f := fun u : ℂ => ((x₁ : ℂ), u)) (by fun_prop) hDm) fun u hu => ?_
      exact ContinuousAt.comp_continuousWithinAt (f := fun u => (x₁ : ℂ) - u) (Complex.continuousAt_arg (Or.inr (him u hu).ne)) (by fun_prop))
    (hσ.cont.comp (f := fun u : ℂ => (ζ u, Zb x₁)) (hf.zd.continuousOn.prodMk continuousOn_const) fun u hu => do_up he hT h0 (hf.zm hu) h1.1)
    (fun u hu => by
      have hn : (x₁ : ℂ) - u ≠ 0 := fun h => by have := him u hu; rw [h] at this; simp at this
      have h2 := N29_1.argOf_product (hL.arg _ (hDm u hu)) (argOf_principal hn)
      convert h2 using 1
      have hn' : u - x₁ ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hn
      show f x₁ - f u = dslope f (x₁ : ℂ) u * _
      rw [dslope_of_ne _ (sub_ne_zero.1 hn'), slope_def_field, ← neg_sub u, mul_neg, div_mul_cancel₀ _ hn', neg_sub])
    fun u hu => by
      have h2 := hσ.arg _ (do_up he hT h0 (hf.zm hu) h1.1)
      rwa [← hval x₁ hx, ← hvalu u hu, add_sub_add_right_eq_sub]
  suffices hin : i = n - d.select 0 1 - c by rw [← hin]; exact hi
  -- an earlier point of the run
  obtain ⟨ρ', hρ', hnear⟩ := hc
  have hZc : ContinuousAt Zb x₁ := hf.edge.cont.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hTc : ∀ᶠ v in 𝓝 x₁, T Z₀ < T (Zb v) := by
    have h2 := (hLo.t_cont he).continuousAt (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-ρ) ρ from ⟨by linarith [hLo.rpos], hLo.rpos⟩))
    have h3 : ContinuousAt (fun v : ℝ => T (Zb x₁ + (Zb v - Zb x₁))) x₁ :=
      ContinuousAt.comp (f := fun v : ℝ => Zb v - Zb x₁) (g := fun x => T (Zb x₁ + x)) (by rw [sub_self]; exact h2) (hZc.sub continuousAt_const)
    have h4 := h3.eventually (lt_mem_nhds (show T Z₀ < T (Zb x₁ + (Zb x₁ - Zb x₁)) by rw [sub_self, add_zero]; exact h01))
    filter_upwards [h4] with v hv
    rwa [add_sub_cancel] at hv
  obtain ⟨v, ⟨⟨hvδ, hvT⟩, hvρ⟩, hdv⟩ : ∃ v, ((v ∈ Ioo (x₁ - δ) (x₁ + δ) ∧ T Z₀ < T (Zb v)) ∧ Zb v ∈ Ioo (Zb x₁ - ρ') (Zb x₁ + ρ')) ∧ d.select (v < x₁) (x₁ < v) := by
    have h2 : ∀ᶠ v in 𝓝 x₁, (v ∈ Ioo (x₁ - δ) (x₁ + δ) ∧ T Z₀ < T (Zb v)) ∧ Zb v ∈ Ioo (Zb x₁ - ρ') (Zb x₁ + ρ') :=
      ((isOpen_Ioo.eventually_mem h11).and hTc).and (hZc.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith)))
    cases d
    · obtain ⟨v, a1, a2⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio x₁) (a := x₁))).exists
      exact ⟨v, a1, a2⟩
    · obtain ⟨v, a1, a2⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi x₁) (a := x₁))).exists
      exact ⟨v, a1, a2⟩
  obtain ⟨hvab, hvr⟩ := hD.sub v hvδ
  have hvb := hb v hvab
  have hvne : v ≠ x₁ := by
    cases d
    · exact (show v < x₁ from hdv).ne
    · exact (show x₁ < v from hdv).ne'
  have hZdir : d.select (Zb v < Zb x₁) (Zb x₁ < Zb v) := by
    cases d
    · exact hf.edge.mono hvab hx hdv
    · exact hf.edge.mono hx hvab hdv
  have hlt : T (Zb v) < T (Zb x₁) := (time_lt hT hvb (hb x₁ hx)).2 hZdir
  have hvJ : Zb v ∈ Jb e q Z₀ := by
    have h2 := (time_lt hT h0 hvb).1 hvT
    have h3 := bank_dir hvb
    unfold Jb
    cases d
    · rw [uIcc_of_le (show Z₀ ≤ -e.U q from le_of_lt (lt_trans h2 h3))]; exact ⟨le_of_lt h2, le_of_lt h3⟩
    · rw [uIcc_of_ge (show -e.U q ≤ Z₀ from le_of_lt (lt_trans h3 h2))]; exact ⟨le_of_lt h3, le_of_lt h2⟩
  have hnb : (𝓝[QH] (v : ℂ)).NeBot := nhds_H_neBot (by simp)
  have hfne : f x₁ ≠ f v := by
    have h2 := (N43_3Fin.Rst.Z_ne he hf hLo hD h11 hvδ hvne.symm).2
    exact h2
  have l1 : Tendsto (fun u => Λ ((x₁ : ℂ), u)) (𝓝[QH] (v : ℂ)) (𝓝 (Λ ((x₁ : ℂ), (v : ℂ)))) :=
    (hL.cont _ (Or.inr ⟨cl_real (hs hx), cl_real (hs hvab), hfne⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous fun u : ℂ => ((x₁ : ℂ), u)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using hDm u hu⟩)
  have l2 := arg_dir (d := d) (Y := v) (Z := x₁) hdv
  have l3 : Tendsto (fun u => σ (ζ u, Zb x₁)) (𝓝[QH] (v : ℂ)) (𝓝 (σ ((Zb v : ℂ), Zb x₁))) := by
    refine (pair_lim hσ.cont ⟨h1.1, Or.inr ⟨Zb v, hvJ, rfl⟩, fun h2 => hfne ?_⟩ ?_).comp (tendsto_nhdsWithin_iff.2 ⟨hf.edge.lim v hvab, ?_⟩)
    · have h2 : Fe e q (Zb v) = Fe e q (Zb x₁) := h2
      rw [← hval x₁ hx, ← hval v hvab, h2]
    · filter_upwards [self_mem_nhdsWithin] with y hy using do_up he hT h0 hy h1.1
    · filter_upwards [self_mem_nhdsWithin] with y hy using hf.zm hy
  have h5 := tendsto_nhds_unique (l1.add l2) ((l3.add_const ((i : ℝ) * (2 * π))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with u hu using (hi u hu).symm))
  rw [hL.symm (cl_real (hs hx)) (cl_real (hs hvab)) hfne, hpair v hvδ x₁ h11 hvne, hnear _ hvJ _ h1.1 hvρ ⟨by linarith, by linarith⟩ hlt] at h5
  have h6 := hLo.arc he hvr (hD.sub x₁ h11).2 (by rw [add_sub_cancel, add_sub_cancel]; exact hlt)
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at h6
  have h6 : Eo e (T (Zb v)) (T (Zb x₁)) = _ := h6
  rw [h6] at h5
  have h7 : ((x₁ - v : ℝ) : ℂ).arg = d.select 0 π := by
    cases d
    · exact Complex.arg_ofReal_of_nonneg (by have : v < x₁ := hdv; linarith)
    · exact Complex.arg_ofReal_of_neg (by have : x₁ < v := hdv; linarith)
  have h8 : ((Zb x₁ - Zb v : ℝ) : ℂ).arg = d.select 0 π := by
    cases d
    · exact Complex.arg_ofReal_of_nonneg (by have : Zb v < Zb x₁ := hZdir; linarith)
    · exact Complex.arg_ofReal_of_neg (by have : Zb x₁ < Zb v := hZdir; linarith)
  rw [h7, h8] at h5
  refine key_int ?_
  cases d
  · change _ + (0 - 0) = _ + 0 + _ + _ at h5
    show ((i : ℝ) - ((n - 0 - c : ℤ) : ℝ)) * _ = 0
    push_cast; linarith
  · change _ + (π - 2 * π) = _ + π + _ + _ at h5
    show ((i : ℝ) - ((n - 1 - c : ℤ) : ℝ)) * _ = 0
    push_cast; linarith

end IGBlueprint.Lib.N78_Mzo
