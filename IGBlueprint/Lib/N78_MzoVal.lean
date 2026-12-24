import IGBlueprint.Lib.N78_MzoCmb

/-!
# Node 78.1, `PoleFarStep`: the value on a run of a ray which goes to `∞`

`Tail`: the ray goes to `∞`, and its end is an arc on which the argument of the ray is the one of an arc from `0`. **`pole_val`**: in a chart with a wall of
argument `2 π M` the value on a run is the one of the integer `M`, up to the order of the wall and the run.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N78_Mvr IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Bk Times bk_sub exists_loc)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f : ℂ → ℂ} {s t s' t' : ℝ} {d : Side} {r : ℝ → ℝ} {A : ℂ → ℝ} {k θ : ℝ} {S : Set ℂ} {μ : ℂ → ℝ} {M : ℤ}

/-- What is known of the end of the ray. -/
structure Tail (k θ : ℝ) (z : ℂ) (γ : Ray) : Prop where
  far : ∀ R : ℝ, ∃ T ∈ Alive (around hWin z) γ, ∀ v ∈ Alive (around hWin z) γ, T < v → R < ‖N43_1Fin.pos hWin z γ v‖
  arc : ∃ T₁ ∈ Alive (around hWin z) γ, ∀ t₂ ∈ Alive (around hWin z) γ, T₁ < t₂ → ∃ (S₂ : ℝ → ℝ) (T₃ : ℝ), T₃ ∈ Alive (around hWin z) γ ∧
    ContinuousOn S₂ (Alive (around hWin z) γ ∩ Ioi t₂) ∧
    (∀ x ∈ Alive (around hWin z) γ ∩ Ioi t₂, ArgOf (S₂ x) (N43_1Fin.pos hWin z γ x - N43_1Fin.pos hWin z γ t₂)) ∧
    (∀ᶠ x in 𝓝[>] t₂, S₂ x = (Passage.ray hWin z γ k θ).arg t₂ x) ∧
    ∀ q ∈ Alive (around hWin z) γ, T₃ < q → S₂ q = (N43_1Fin.pos hWin z γ q).arg + (1 - N43_1Fin.pos hWin z γ t₂ / N43_1Fin.pos hWin z γ q).arg

theorem later_mem {e : PlaneRay} {q Z₀ Z : ℝ} {T : ℝ → ℝ} (hT : Times e q T) (h0 : Z₀ ∈ Bk d e q) (hZ : Z ∈ Bk d e q) (h : T Z₀ < T Z) : Z ∈ Jo e q Z₀ := by
  have h2 := (time_lt hT h0 hZ).1 h
  have h3 := bank_dir hZ
  refine ⟨?_, ne_tip hZ⟩
  unfold Jb
  cases d
  · rw [uIcc_of_le (show Z₀ ≤ -e.U q from le_of_lt (lt_trans h2 h3))]; exact ⟨le_of_lt h2, le_of_lt h3⟩
  · rw [uIcc_of_ge (show -e.U q ≤ Z₀ from le_of_lt (lt_trans h3 h2))]; exact ⟨le_of_lt h3, le_of_lt h2⟩

theorem max_alive {u v : ℝ} (hu : u ∈ Alive (around hWin z) γ) (hv : v ∈ Alive (around hWin z) γ) : max u v ∈ Alive (around hWin z) γ := by
  rcases max_choice u v with h | h <;> rw [h] <;> assumption

/-- A good late time. -/
theorem late_time (hf : N28_2Fin.Fine (around hWin z) γ) (hpl : Pl z γ) (hE : Tail k θ z γ) {t₁ : ℝ} (h1 : t₁ ∈ Alive (around hWin z) γ) (C : ℝ) :
    ∃ t₂ ∈ Alive (around hWin z) γ, t₁ < t₂ ∧ ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ t₂ < q ∧ C < ‖N43_1Fin.pos hWin z γ q‖ ∧
      (∀ x ≤ t₂, ‖N43_1Fin.pos hWin z γ x‖ < ‖N43_1Fin.pos hWin z γ q‖) ∧ (∀ x < (q : ℝ), N43_1Fin.pos hWin z γ x ≠ N43_1Fin.pos hWin z γ q) ∧
      ∃ S₂ : ℝ → ℝ, ContinuousOn S₂ (Ioc t₂ q) ∧ (∀ x ∈ Ioc t₂ (q : ℝ), ArgOf (S₂ x) (N43_1Fin.pos hWin z γ x - N43_1Fin.pos hWin z γ t₂)) ∧
        (∀ᶠ x in 𝓝[>] t₂, S₂ x = (Passage.ray hWin z γ k θ).arg t₂ x) ∧
        S₂ q = (N43_1Fin.pos hWin z γ q).arg + (1 - N43_1Fin.pos hWin z γ t₂ / N43_1Fin.pos hWin z γ q).arg := by
  obtain ⟨T₁, hT₁, harc⟩ := hE.arc
  obtain ⟨t₂, ht₂, h2⟩ := exists_rat hf (max_alive h1 hT₁)
  obtain ⟨S₂, T₃, hT₃, a1, a2, a3, a4⟩ := harc t₂ ht₂ ((le_max_right _ _).trans_lt h2)
  obtain ⟨q₀, hq₀, h3⟩ := exists_rat hf ht₂
  obtain ⟨e, he, hR⟩ := hpl q₀ hq₀
  obtain ⟨R, hR⟩ := past_bdd he hR h3.le
  obtain ⟨T₄, hT₄, h4⟩ := hE.far (max C R)
  obtain ⟨q, hq, h5⟩ := exists_rat hf (max_alive (max_alive ht₂ hT₃) hT₄)
  have b1 : (t₂ : ℝ) < q := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h5
  have b2 : T₃ < q := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h5
  have b3 := h4 q hq ((le_max_right _ _).trans_lt h5)
  have b4 : ∀ x ≤ (t₂ : ℝ), ‖N43_1Fin.pos hWin z γ x‖ < ‖N43_1Fin.pos hWin z γ q‖ := fun x hx => (hR x hx).trans_lt ((le_max_right _ _).trans_lt b3)
  have hsub : Ioc (t₂ : ℝ) q ⊆ Alive (around hWin z) γ ∩ Ioi (t₂ : ℝ) := fun x hx => ⟨N28_2Fin.low_alive hq hx.2, hx.1⟩
  refine ⟨t₂, ht₂, (le_max_left _ _).trans_lt h2, q, hq, b1, (le_max_left _ _).trans_lt b3, b4, fun x hx h6 => ?_, S₂, a1.mono hsub,
    fun x hx => a2 x (hsub hx), a3, a4 q hq b2⟩
  rcases le_or_gt x t₂ with h7 | h7
  · exact (b4 x h7).ne (by rw [h6])
  · obtain ⟨S₃, -, -, -, c2, -⟩ := harc x (N28_2Fin.low_alive hq hx.le) (((le_max_right _ _).trans_lt h2).trans h7)
    exact (c2 q ⟨hq, hx⟩).1 (sub_eq_zero.2 h6.symm)

/-- **The value on a run.** -/
theorem pole_val (hz : z ∈ H) (hS : Sit k θ z γ S μ) (hE : Tail k θ z γ) (h : Cht z γ f s t) (h' : Cht z γ f s' t') (hm : MapsTo f QH S)
    (hmH : MapsTo f QH QH) (hA : Lift QH f A) (hr : Tm z γ f d s t r) (hst : s < t) (hst' : s' < t')
    (hW : ∀ x ∈ Ioo s' t', (f x).im = 0 ∧ Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * M))) (ho : t' ≤ s ∨ t ≤ s') :
    ∀ x ∈ Ioo s t, Tendsto (fun y => μ (f y) - chi k * A y) (𝓝[QH] (x : ℂ)) (𝓝 (vl k θ d (M - (if t ≤ s' then 1 else 0) + d.select 0 1))) := by
  have hP := path_of_fine h.fine
  obtain ⟨x₁, hx1, hx2⟩ := exists_between hst
  obtain ⟨w₀, hw1, hw2⟩ := exists_between hst'
  have hx : x₁ ∈ Ioo s t := ⟨hx1, hx2⟩
  have hw : w₀ ∈ Ioo s' t' := ⟨hw1, hw2⟩
  have hne : x₁ ≠ w₀ := by rcases ho with h1 | h1 <;> intro h2 <;> linarith
  have hiff : (x₁ < w₀) = (t ≤ s') := propext ⟨fun h1 => ho.resolve_left fun h2 => by linarith, fun h1 => by linarith⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (arc_cont h h' hx hw)).isBounded.exists_norm_le
  have ht1 := hr.mem x₁ hx
  have hv1 := hr.val x₁ hx
  obtain ⟨t₂, ht₂, h12, q, hq, h2q, hCq, hfar, hsim, S₂, S1, S2, S3, S4⟩ := late_time h.fine hS.reads hE ht1 C
  have h1q : r x₁ < q := h12.trans h2q
  obtain ⟨e, he, hR, hB⟩ := hS.pl q hq
  have hO := out_wall hz h' hw (hW w₀ hw).1 hq
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hTi : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨a, b, gL, ζ, Zb, hab, hs, hf, hb, hτ⟩ := bank_at he hR h hO hr hx h1q hTi
  have hpt : ∀ v ≤ (q : ℝ), e.η v + z = N43_1Fin.pos hWin z γ v := fun v hv => (pos_plane he hR hv).symm
  obtain ⟨Λ, hL⟩ := exists_sec h hA
  -- an earlier point
  obtain ⟨v₀, hv0, hd0⟩ : ∃ v ∈ Ioo a b, d.select (v < x₁) (x₁ < v) := by
    cases d
    · obtain ⟨v, a1, a2⟩ := exists_between hab.1; exact ⟨v, ⟨a1, a2.trans hab.2⟩, a2⟩
    · obtain ⟨v, a1, a2⟩ := exists_between hab.2; exact ⟨v, ⟨hab.1.trans a1, a2⟩, a1⟩
  have hlt : T (Zb v₀) < T (Zb x₁) := by
    rw [← (hτ v₀ hv0).2, ← (hτ x₁ hab).2]; exact hr.dir v₀ (hs hv0) x₁ hx hd0
  have hZ0 := hb v₀ hv0
  have hZ1 := hb x₁ hab
  have hJ1 := later_mem hTi hZ0 hZ1 hlt
  obtain ⟨σ, hσ⟩ := exists_sig he hTi hZ0
  obtain ⟨c, hc⟩ := exists_near he hTi hZ0 hσ one_mem (ne_tip hZ0)
  have hc1 := near_all he hTi hZ0 hσ hc hJ1
  have hT1' : T (Zb x₁) = r x₁ := (hτ x₁ hab).2.symm
  have hsim' : ∀ x < (q : ℝ), e.η x ≠ e.η q := fun x hx h2 => hsim x hx (by rw [← hpt x hx.le, ← hpt q le_rfl, h2])
  -- from the bank to the tip
  have hend := bank_end he hTi hZ0 hsim' hσ hc (z := z) (t₂ := t₂) (S₂ := S₂) (by rw [hT1'] at hlt; exact hlt.le.trans h12.le) h2q
    (fun x hx => by rw [hpt x (hx.2.trans h2q.le), hpt q le_rfl]; exact hfar x hx.2) S1
    (fun x hx => by have h3 := S2 x hx; rwa [← hpt x hx.2, ← hpt t₂ h2q.le, add_sub_add_right_eq_sub] at h3)
    (by
      filter_upwards [S3, Ioo_mem_nhdsGT h2q] with x h3 h4
      rw [h3]; exact IGBlueprint.Lib.N31_5Fin.Com.arg_reads hR he h4.1 h4.2.le)
    (by rw [hpt q le_rfl, hpt t₂ h2q.le]; exact S4) (Zb x₁) hJ1 (by rw [hT1']; exact h12.le)
  rw [hT1', hpt q le_rfl, hpt _ h1q.le] at hend
  have hpc : ContinuousOn (N43_1Fin.pos hWin z γ) (Icc (r x₁) q) := hP.cont.mono fun v hv => N28_2Fin.low_alive hq hv.2
  have hfe1 : Fe e q (Zb x₁) + z = N43_1Fin.pos hWin z γ (r x₁) := by rw [fe_bank he hTi hZ1, hT1', hpt _ h1q.le]
  obtain ⟨α, α1, α2, α3⟩ := path_bank he hR hTi hZ0 hσ h1q hpc hJ1.1 hfe1
  have hoff : ∀ u ∈ QH, ∀ v ∈ Icc (r x₁) (q : ℝ), f u ≠ N43_1Fin.pos hWin z γ v := fun u hu v hv => (h.off u hu).2 v (N28_2Fin.low_alive hq hv.2)
  obtain ⟨n, hn1, hn2⟩ := run_bank he hTi h hL hf hs hb hab hZ0 hσ hJ1 hlt hc1 fun u hu => by rw [hv1]; exact hoff u hu _ ⟨le_rfl, h1q.le⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := wall_view h h' hmH hA hL hx hw hW hne h1q hpc (fun v hv => hP.maps (N28_2Fin.low_alive hq hv.2)) hoff hv1.symm
    fun τ hτ => (hC _ ⟨τ, hτ, rfl⟩).trans_lt hCq
  -- the two arguments of the path
  have hvalu : ∀ u ∈ QH, Fe e q (ζ u) + z = f u := fun u hu => by
    unfold Fe; rw [hf.eq u hu, hf.ge u hu]; ring
  obtain ⟨i, hi⟩ := arg_const (S := Icc (r x₁) (q : ℝ) ×ˢ Ioo (0:ℝ) 1) (isPreconnected_Icc.prod isPreconnected_Ioo) g1
    (y := fun x => α (x.1, ζ (arcPt w₀ x₁ x.2))) (α1.comp (f := fun x : ℝ × ℝ => (x.1, ζ (arcPt w₀ x₁ x.2)))
      (continuousOn_fst.prodMk (hf.zd.continuousOn.comp ((arcPt_cont w₀ x₁).comp continuous_snd).continuousOn fun x hx => arcPt_mem _ _ hx.2))
      fun x hx => ⟨hx.1, hf.zm (arcPt_mem _ _ hx.2)⟩) g2 fun x hx => by
        have h3 := α2 (x.1, ζ (arcPt w₀ x₁ x.2)) ⟨hx.1, hf.zm (arcPt_mem _ _ hx.2)⟩
        rwa [hvalu _ (arcPt_mem _ _ hx.2)] at h3
  set P := N43_1Fin.pos hWin z γ q with hPdef
  have key : ∀ τ ∈ Ioo (0:ℝ) 1, σ (ζ (arcPt w₀ x₁ τ), -e.U q) =
      P.arg + (1 - f (arcPt w₀ x₁ τ) / P).arg + ((M : ℝ) - if x₁ < w₀ then 1 else 0) * (2 * π) - ((n - d.select 0 1 - c : ℤ) : ℝ) * (2 * π) := fun τ hτ => by
    have hu := arcPt_mem w₀ x₁ hτ
    have a1 : g (q, τ) = α (q, ζ (arcPt w₀ x₁ τ)) + i * (2 * π) := hi (q, τ) ⟨⟨h1q.le, le_rfl⟩, hτ⟩
    have a2 : g (r x₁, τ) = α (r x₁, ζ (arcPt w₀ x₁ τ)) + i * (2 * π) := hi (r x₁, τ) ⟨⟨le_rfl, h1q.le⟩, hτ⟩
    have a3 := α3 _ (hf.zm hu)
    have a4 := hn2 _ hu
    rw [← g3 τ hτ] at a4
    have a5 := g4 τ hτ
    linarith
  have hnb : (𝓝[Ioo (0:ℝ) 1] (1:ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT one_pos]; infer_instance
  have l0 : Tendsto (arcPt w₀ x₁) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝[QH] (x₁ : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨by
    have := ((arcPt_cont w₀ x₁).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (0:ℝ) 1)); rwa [arcPt_one] at this, by
    filter_upwards [self_mem_nhdsWithin] with τ hτ using arcPt_mem _ _ hτ⟩
  have hsm : ‖f x₁‖ < ‖P‖ := by rw [hv1]; exact hfar _ h12.le
  have hP0 : P ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hsm)
  have l1 : Tendsto (fun τ => σ (ζ (arcPt w₀ x₁ τ), -e.U q)) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (σ ((Zb x₁ : ℂ), -e.U q))) := by
    refine ((pair_lim hσ.cont ⟨tip_mem, Or.inr ⟨Zb x₁, hJ1.1, rfl⟩, fun h2 => ?_⟩ ?_).comp (tendsto_nhdsWithin_iff.2 ⟨hf.edge.lim x₁ hab, ?_⟩)).comp l0
    · have h2 : Fe e q (Zb x₁) = Fe e q ((-e.U q : ℝ) : ℂ) := h2
      rw [fe_bank he hTi hZ1, fe_tip he, hT1'] at h2
      exact hsim' _ h1q h2
    · filter_upwards [self_mem_nhdsWithin] with y hy using do_up he hTi hZ0 hy tip_mem
    · filter_upwards [self_mem_nhdsWithin] with y hy using hf.zm hy
  have l2 : Tendsto (fun τ => (1 - f (arcPt w₀ x₁ τ) / P).arg) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (1 - f x₁ / P).arg) :=
    (Complex.continuousAt_arg (Or.inl (one_sub_re hsm))).tendsto.comp (tendsto_const_nhds.sub (((h.lim hx).comp l0).div_const P))
  have h5 := tendsto_nhds_unique l1 ((((tendsto_const_nhds.add l2).add_const _).sub_const _).congr' (by
    filter_upwards [self_mem_nhdsWithin] with τ hτ using (key τ hτ).symm))
  rw [hend, hv1] at h5
  have hn : n = M - (if t ≤ s' then 1 else 0) + d.select 0 1 := by
    simp only [hiff] at h5
    refine key_int ?_
    push_cast at h5 ⊢
    split_ifs at h5 ⊢ <;> linarith
  rw [← hn]
  exact run_all hS h hm hA hr hx (val_at hS.flow he hR hB h hO hm hs hf hTi hb hab hn1)

end IGBlueprint.Lib.N78_Mzo
