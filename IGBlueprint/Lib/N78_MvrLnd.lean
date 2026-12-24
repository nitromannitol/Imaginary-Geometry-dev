import IGBlueprint.Lib.N78_MvrWal

/-!
# Node 78.1, one seed line alone: the value at the landing

The ray lands at the real point `y` with the terminal index `j`. The chart has a wall with the argument `2 π m` on one side of `x₀`, and the ray, ending
at `y`, on the other side. `land_val`: the integer of the value along the ray is `m - j` after a run forward, `m - j + 1` before a run backward.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times bk_sub)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_disk)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f : ℂ → ℂ} {s t u w ra rb x₀ y : ℝ} {d : Side} {r : ℝ → ℝ} {A : ℂ → ℝ} {k θ k' θ' : ℝ} {S : Set ℂ} {m : ℂ → ℝ}

/-- The run approaches the end of the ray. -/
theorem time_late (hr : Lnd z γ y) (hpl : Pl z γ) (hc : ContinuousAt (fun x : ℝ => f x) x₀) (hy : f x₀ = y) (hT : Tm z γ f d ra rb r) :
    Tendsto r (𝓝[Ioo ra rb] x₀) (late (Alive (around hWin z) γ)) := by
  intro V hV
  obtain ⟨v, hv, hsub⟩ := (mem_late hr.path.ne).1 hV
  have h1 : ∀ᶠ x : ℝ in 𝓝 x₀, f x ∈ {w | w = z ∨ ∃ t ≤ v, w = N43_1Fin.pos hWin z γ t}ᶜ :=
    hc.eventually ((hr.closed_past hpl hv).isOpen_compl.mem_nhds (by show f (x₀ : ℂ) ∈ _; rw [hy]; exact hr.x_past hv))
  show ∀ᶠ x in 𝓝[Ioo ra rb] x₀, r x ∈ V
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with x hx h2
  refine hsub ⟨hT.mem x hx, ?_⟩
  by_contra h3
  exact h2 (Or.inr ⟨r x, not_lt.1 h3, hT.val x hx⟩)

/-- **The value along a ray which ends next to a wall.** -/
theorem land_val (hS : Sit k θ z γ S m) (h : Cht z γ f s t) (hm : MapsTo f QH S) (hmH : MapsTo f QH QH) (hA : Lift QH f A) (hr : Lnd z γ y)
    (hx : x₀ ∈ Ioo s t) (hy : f x₀ = y) {j n₀ : ℤ} (hj : (Passage.ray hWin z γ k' θ').terminalIndex y j)
    (hT : Tm z γ f d ra rb r) (hrs : Ioo ra rb ⊆ Ioo s t) (hrr : ra < rb) (hend : x₀ = d.select rb ra)
    (hws : Ioo u w ⊆ Ioo s t) (huw : u < w) (hwe : x₀ = u ∨ x₀ = w)
    (hw : ∀ x ∈ Ioo u w, (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * n₀))) :
    ∀ x ∈ Ioo ra rb, Tendsto (fun y => m (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (vl k θ d (n₀ - j + d.select 0 1))) := by
  have hpi := Real.pi_pos
  have hP := hr.path
  have hfc : ContinuousAt (fun x : ℝ => f x) x₀ :=
    (h.cont.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn fun x hx => cl_real hx).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hnb : (𝓝[Ioo ra rb] x₀).NeBot := by
    cases d
    · rw [show x₀ = rb from hend, nhdsWithin_Ioo_eq_nhdsLT hrr]; infer_instance
    · rw [show x₀ = ra from hend, nhdsWithin_Ioo_eq_nhdsGT hrr]; infer_instance
  have hlate := time_late hr hS.reads hfc hy hT
  obtain ⟨s₀, hs₀, hlog⟩ := hr.log_close
  have e0 : ∀ᶠ v in late (Alive (around hWin z) γ), s₀ < v := (mem_late hP.ne).2 ⟨s₀, hs₀, fun v hv => hv.2⟩
  obtain ⟨x₁, ⟨hx1, hs1⟩, hj1⟩ := (((eventually_mem_nhdsWithin (s := Ioo ra rb) (a := x₀)).and (hlate.eventually e0)).and (hlate.eventually hj.2)).exists
  have m1 := hT.mem x₁ hx1
  have v1 := hT.val x₁ hx1
  have hj2 : Tendsto ((Passage.ray hWin z γ k' θ').arg (r x₁)) (late (Alive (around hWin z) γ)) (𝓝 (((y : ℂ) - f x₁).arg + j * fullTurn)) := by
    have := hj1.2
    rwa [N43_1Fin.ray_pos_eq hr.fine m1, ← v1] at this
  have him : 0 < (f x₁).im := by rw [v1]; exact hP.maps m1
  -- the frame at `x₁`
  have hrs' := (Ioo_subset_Ioo_iff hrr).1 hrs
  have hc' := h.sub hrs'.1 hrs'.2
  obtain ⟨q, hq, hlt, hO⟩ := exists_out hc' hS.reads hT hx1
  obtain ⟨e, he, hR, hB⟩ := hS.pl q hq
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hTi : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨a, b, gL, ζ, Z, hab, hs, hf, hb, hτ⟩ := bank_at he hR hc' hO hT hx1 hlt hTi
  obtain ⟨Λ, hL⟩ := exists_sec h hA
  obtain ⟨ρ, hLo⟩ := N27_1Fin.exists_loc (d := d) he hTi (hb x₁ hab)
  obtain ⟨δ, hD⟩ := exists_disk hf hab hLo.rpos
  obtain ⟨n, hpair, hdiag⟩ := sec_near hL he hf (hs.trans hrs) hLo hD
  have hδ := hD.pos
  have h11 : x₁ ∈ Ioo (x₁ - δ) (x₁ + δ) := ⟨by linarith, by linarith⟩
  have hval := val_at hS.flow he hR hB hc' hO hm hs hf hTi hb hab (dg_ev hdiag h11)
  suffices hn : n = n₀ - j + d.select 0 1 by
    rw [← hn]; exact run_all hS hc' hm hA hT hx1 hval
  -- later points of the run
  set J : Set ℝ := d.select (Ioo x₁ x₀) (Ioo x₀ x₁) with hJ
  have hJs : ∀ v ∈ J, v ∈ Ioo ra rb ∧ d.select (x₁ < v) (v < x₁) := fun v hv => by
    cases d
    · have hv' : v ∈ Ioo x₁ x₀ := hv
      exact ⟨⟨hx1.1.trans hv'.1, hv'.2.trans_eq hend⟩, hv'.1⟩
    · have hv' : v ∈ Ioo x₀ x₁ := hv
      exact ⟨⟨(show ra = x₀ from hend.symm).trans_lt hv'.1, hv'.2.trans hx1.2⟩, hv'.2⟩
  have hJp : IsPreconnected J := by cases d <;> exact isPreconnected_Ioo
  have hJb : (𝓝[J] x₀).NeBot := by
    cases d
    · show (𝓝[Ioo x₁ x₀] x₀).NeBot
      rw [nhdsWithin_Ioo_eq_nhdsLT (hx1.2.trans_eq hend.symm)]; infer_instance
    · show (𝓝[Ioo x₀ x₁] x₀).NeBot
      rw [nhdsWithin_Ioo_eq_nhdsGT ((show x₀ = ra from hend).trans_lt hx1.1)]; infer_instance
  have hafter : ∀ v ∈ J, r v ∈ Alive (around hWin z) γ ∩ Ioi (r x₁) := fun v hv =>
    ⟨hT.mem v (hJs v hv).1, hT.dir x₁ hx1 v (hJs v hv).1 (hJs v hv).2⟩
  have hsd : ∀ v ∈ J, ((v - x₁ : ℝ) : ℂ).arg = d.select 0 π ∧ (v : ℝ) ≠ x₁ := fun v hv => by
    have h2 := (hJs v hv).2
    cases d
    · have h2 : x₁ < v := h2
      exact ⟨Complex.arg_ofReal_of_nonneg (by linarith), h2.ne'⟩
    · have h2 : v < x₁ := h2
      exact ⟨Complex.arg_ofReal_of_neg (by linarith), h2.ne⟩
  obtain ⟨a1, a2⟩ := hr.arg_late (k := k') (θ := θ') hlog m1 hs1
  have hcl1 := cl_real (hrs hx1)
  have hDv : ∀ v ∈ J, ((x₁ : ℂ), (v : ℂ)) ∈ Dm f s t := fun v hv => Or.inr ⟨hcl1, cl_real (hrs (hJs v hv).1), fun h0 => by
    have h1 := (a2 _ (hafter v hv)).1
    simp only at h0
    rw [← hT.val v (hJs v hv).1, ← v1, h0, sub_self] at h1
    exact h1 rfl⟩
  obtain ⟨i, hi⟩ := arg_const hJp (x := fun v : ℝ => Λ ((x₁ : ℂ), (v : ℂ)))
    (y := fun v => (Passage.ray hWin z γ k' θ').arg (r x₁) (r v) - d.select 0 π) (z := fun v : ℝ => dslope f x₁ v)
    (hL.cont.comp (f := fun v : ℝ => ((x₁ : ℂ), (v : ℂ))) (by fun_prop) hDv)
    ((a1.comp (hT.cont.mono fun v hv => (hJs v hv).1) hafter).sub continuousOn_const) (fun v hv => hL.arg _ (hDv v hv)) fun v hv => by
      have h5 := a2 _ (hafter v hv)
      rw [← hT.val v (hJs v hv).1, ← v1] at h5
      obtain ⟨h6, h7⟩ := hsd v hv
      have h8 : ((v - x₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h7
      have h9 := argOf_div h5 (argOf_principal h8)
      rw [h6] at h9
      rw [dslope_of_ne _ fun h => h7 (Complex.ofReal_injective h), slope_def_field, ← Complex.ofReal_sub]
      exact h9
  -- the integer near `x₁`
  have hin : i = n := by
    obtain ⟨v, hv, hvδ⟩ : ∃ v ∈ J, v ∈ Ioo (x₁ - δ) (x₁ + δ) := by
      cases d
      · obtain ⟨v, b1, b2⟩ := exists_between (lt_min (show x₁ < x₀ from hx1.2.trans_eq hend.symm) (show x₁ < x₁ + δ by linarith))
        exact ⟨v, (⟨b1, b2.trans_le (min_le_left _ _)⟩ : v ∈ Ioo x₁ x₀), by linarith, b2.trans_le (min_le_right _ _)⟩
      · obtain ⟨v, b1, b2⟩ := exists_between (max_lt (show x₀ < x₁ from (show x₀ = ra from hend).trans_lt hx1.1) (show x₁ - δ < x₁ by linarith))
        exact ⟨v, (⟨(le_max_left _ _).trans_lt b1, b2⟩ : v ∈ Ioo x₀ x₁), (le_max_right _ _).trans_lt b1, by linarith⟩
    obtain ⟨h6, h7⟩ := hsd v hv
    have hvb := (hD.sub v hvδ).1
    have e1 : ∀ s, Z x₁ + (Z s - Z x₁) = Z s := fun s => by ring
    have hltT := (hafter v hv).2
    rw [mem_Ioi, (hτ x₁ hab).2, (hτ v hvb).2] at hltT
    have h2 := hLo.arc he (hD.sub x₁ h11).2 (hD.sub v hvδ).2 (by rw [e1, e1]; exact hltT)
    rw [e1, e1] at h2
    have h3 := hi v hv
    rw [hpair x₁ h11 v hvδ h7.symm, (hτ x₁ hab).2, (hτ v hvb).2, IGBlueprint.Lib.N31_5Fin.Com.arg_reads (k := k') (θ := θ') hR he hltT
      (by rw [← (hτ v hvb).2]; exact (hτ v hvb).1.le), h2] at h3
    have h4 : ((Z v - Z x₁ - (Z x₁ - Z x₁) : ℝ) : ℂ).arg = d.select 0 π := by
      have h5 := (hJs v hv).2
      cases d
      · have h5 := hf.edge.mono hab hvb h5
        exact Complex.arg_ofReal_of_nonneg (by linarith)
      · have h5 := hf.edge.mono hvb hab h5
        exact Complex.arg_ofReal_of_neg (by linarith)
    rw [h4] at h3
    exact key_int (by linarith)
  -- the limit at `x₀`
  have hne : f x₁ ≠ f x₀ := fun h0 => by rw [h0, hy] at him; simp at him
  have hmem : ((x₁ : ℂ), (x₀ : ℂ)) ∈ Dm f s t := Or.inr ⟨hcl1, cl_real hx, hne⟩
  have l1 : Tendsto (fun v : ℝ => Λ ((x₁ : ℂ), (v : ℂ))) (𝓝[J] x₀) (𝓝 (Λ ((x₁ : ℂ), (x₀ : ℂ)))) :=
    (hL.cont _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun v : ℝ => ((x₁ : ℂ), (v : ℂ))).tendsto _).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with v hv using hDv v hv⟩)
  have l2 := ((hj2.comp (hlate.mono_left (nhdsWithin_mono _ fun v hv => (hJs v hv).1))).sub_const (d.select 0 π)).add_const ((i : ℝ) * (2 * π))
  have h5 := tendsto_nhds_unique l1 (l2.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (hi v hv).symm))
  rw [hL.symm hcl1 (cl_real hx) hne, wall_int h hmH hL hx hws huw hwe (by rw [hy]; simp) hw hcl1 him, hy, hin] at h5
  have h6 : ((y : ℂ) - f x₁).arg = (f x₁ - y).arg - π := by
    rw [← neg_sub (f x₁) (y : ℂ)]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact him)
  rw [h6, ← Complex.ofReal_sub] at h5
  unfold fullTurn at h5
  cases d
  · have h7 : x₁ < x₀ := hx1.2.trans_eq hend.symm
    rw [Complex.arg_ofReal_of_neg (by linarith)] at h5
    change _ = _ - (0 : ℝ) + _ at h5
    refine key_int ?_
    show ((n : ℝ) - ((n₀ - j + 0 : ℤ) : ℝ)) * (2 * π) = 0
    push_cast; linarith
  · have h7 : x₀ < x₁ := (show x₀ = ra from hend).trans_lt hx1.1
    rw [Complex.arg_ofReal_of_nonneg (by linarith)] at h5
    change _ = _ - π + _ at h5
    refine key_int ?_
    show ((n : ℝ) - ((n₀ - j + 1 : ℤ) : ℝ)) * (2 * π) = 0
    push_cast; linarith

end IGBlueprint.Lib.N78_Mvr
