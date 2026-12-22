import IGBlueprint.Lib.N29_4FinIncr

/-! # Node 29.4: the Loewner equation for the imaginary part -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

section
variable (hc : Core P F X q w b G Wb e) (hf : FlatW X G Wb) (hw : w.legal) (hq : 0 < q)
  (hM : A0 w ≤ M) {v : ℂ} (hv : 200 * M ≤ v.im)
include hw hM hv

include hc hf hq in
/-- **The Loewner equation for the imaginary part** at a high point. -/
theorem im_loewner [IsProbabilityMeasure P] : ∀ᵐ ω ∂P, ∀ t ≤ Sg X w G Wb e M ω,
    (Gf (X ω) t v).im = v.im + (Ih (X ω) (Wb ω) v t).im := by
  have hM1 := (A0_ge w).trans hM
  have hcc := cc_pos hq
  have hv50 : 50 * M ≤ v.im := by linarith
  have hv0 : 0 < v.im := by linarith
  set S := Sg X w G Wb e M with hS
  have hSst := hc.Sst hw M
  have hη : ∀ ω ∈ G, ∀ s ≤ S ω, ‖(X ω).η s‖ ≤ M := fun ω hω => hc.toPre.bdM hw hM hω
  have hminS : ∀ (t : ℝ≥0) ω, min t (S ω) ≤ S ω := fun t ω => min_le_right _ _
  have hmono : ∀ ω {s t : ℝ≥0}, s ≤ t → min s (S ω) ≤ min t (S ω) := fun ω s t h =>
    min_le_min_right _ h
  -- the processes
  have rA := hc.regA hw hM
  have rN := hc.regN (b := b) hw hq hM hv50
  have rJ := (hc.regG hw hM hv50).1
  have rC : Reg P F G S (Cp X) := hc.regC hw hM
  have rα := regAl hw hM hv hc.toPre hq
  set Iw : Ω → ℝ≥0 → ℝ := fun ω s => (Ih (X ω) (Wb ω) v s).im with hIw
  have hIinc : ∀ ω ∈ G, ∀ s t, s ≤ t → t ≤ S ω → ‖Ih (X ω) (Wb ω) v t - Ih (X ω) (Wb ω) v s‖ ≤
      Cp X ω t - Cp X ω s := fun ω hω s t hst ht =>
    Ih_norm (hc.val ω hω) (hc.Wc ω hω) (hf ω hω) hM1 (hη ω hω) hv50 hst ht
  have hCc : ∀ ω ∈ G, Continuous (Cp X ω) := fun ω hω =>
    NNReal.continuous_coe.comp (cap_cont (hc.val ω hω))
  have hIc : ∀ ω ∈ G, ContinuousOn (Iw ω) (Iic (S ω)) := by
    intro ω hω
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (hCc ω hω) s ε hε
    refine ⟨δ, hδ, fun t ht hts => ?_⟩
    have h1 := h t hts
    rw [Real.dist_eq] at h1 ⊢
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    rcases le_total s t with hst | hst
    · exact ((hIinc ω hω s t hst ht).trans (le_abs_self _)).trans_lt h1
    · rw [norm_sub_rev]; rw [abs_sub_comm] at h1
      exact ((hIinc ω hω t s hst hs).trans (le_abs_self _)).trans_lt h1
  have hIb : ∀ ω ∈ G, ∀ s ≤ S ω, |Iw ω s| ≤ M ^ 2 := fun ω hω s hs => by
    have h1 := hIinc ω hω 0 s zero_le hs
    rw [Ih_zero (hc.val ω hω), sub_zero] at h1
    have h2 : Cp X ω 0 = 0 := by unfold Cp; rw [cap_zero (hc.val ω hω)]; rfl
    have h3 := two_cap_le (hc.val ω hω) (by linarith : 0 < M) (fun r hr => hη ω hω r (le_trans hr hs))
    refine (Complex.abs_im_le_norm _).trans (h1.trans ?_)
    rw [h2, sub_zero]; unfold Cp; linarith [NNReal.coe_nonneg ((X ω).cap s)]
  have hIstc : ∀ ω, Continuous (St G S Iw · ω) := fun ω => by
    unfold St
    by_cases hω : ω ∈ G
    · simp only [hω, if_true]
      exact (hIc ω hω).comp_continuous (continuous_id.min continuous_const) fun t => mem_Iic.2 (min_le_right _ _)
    · simp only [hω, if_false]; exact continuous_const
  have hIst : ∀ ω s t, s ≤ t → ∃ r ∈ Icc s t, St G S Iw t ω - St G S Iw s ω =
      (cc q)⁻¹ * (St G S (al X q Wb v) r ω * (St G S (Cp X) t ω - St G S (Cp X) s ω)) := by
    intro ω s t hst
    by_cases hω : ω ∈ G
    · obtain ⟨r, hr, he⟩ := Ih_mvt (hc.val ω hω) (hc.Wc ω hω) (hf ω hω) hM1 (hη ω hω) hv50
        (hmono ω hst) (hminS t ω)
      -- find a time of `[s, t]` whose stopped value is `r`
      have hr' : ∃ r' ∈ Icc s t, min r' (S ω) = r := by
        rcases le_total s (S ω) with h1 | h1
        · rw [min_eq_left h1] at hr
          refine ⟨r, ⟨hr.1, hr.2.trans (min_le_left _ _)⟩, min_eq_left (hr.2.trans (min_le_right _ _))⟩
        · refine ⟨s, left_mem_Icc.2 hst, ?_⟩
          rw [min_eq_right h1, min_eq_right (h1.trans hst)] at hr
          rw [min_eq_right h1]; exact le_antisymm hr.1 hr.2
      obtain ⟨r', hr1, hr2⟩ := hr'
      refine ⟨r', hr1, ?_⟩
      unfold St
      simp only [hω, if_true, hr2]
      rw [he]; unfold al Cp; field_simp
    · exact ⟨s, left_mem_Icc.2 hst, by simp [St, hω]⟩
  have hI0 : ∀ ω, St G S Iw 0 ω = 0 := fun ω => by
    unfold St
    split_ifs with hω
    · rw [min_eq_left zero_le]; simp only [Iw]; rw [Ih_zero (hc.val ω hω)]; rfl
    · rfl
  have hCm : ∀ ω, Monotone (St G S (Cp X) · ω) := St_cap_mono hc.toPre S
  have hIm := meas_of_mvt (𝓖 := nullAugmented F P) rα.St_cont hCm rα.meas rC.meas hIst hI0
  obtain ⟨C1, hC1, b1⟩ := rA.St_bdd
  obtain ⟨C2, hC2, b2⟩ := rN.St_bdd
  obtain ⟨C3, hC3, b3⟩ := rJ.St_bdd
  obtain ⟨C4, hC4, b4⟩ := rC.St_bdd
  obtain ⟨C5, hC5, b5⟩ := rα.St_bdd
  have hSw := Sw_nonneg w
  have hUU := UU_nonneg w (by linarith : 0 ≤ M)
  have hEE := EE_nonneg w (by linarith : 0 ≤ M)
  set B := 2 * (Sw w * UU w M) + EE w M with hB
  have hB0 : 0 ≤ B := by positivity
  set k1 := cc q * 4
  set k2 := cc q * (2 + Sw w + EE w M) + |chi q|
  set k3 := cc q * (2 + B)
  have hk1 : 0 ≤ k1 := by positivity
  have hk2 : 0 ≤ k2 := by positivity
  have hk3 : 0 ≤ k3 := by positivity
  set Cn := M ^ 2 + Sw w * UU w M + EE w M
  have hCn : 0 ≤ Cn := by positivity
  set K := C1 + C2 + C3 + C4 + C5 + Cn + M ^ 2 + k1 + k2 + k3 + 1 with hK
  have hM2 : 0 ≤ M ^ 2 := by positivity
  have hcut : ∀ {f : Ω → ℝ≥0 → ℝ}, (∀ ω ∈ G, Monotone (f ω)) → ∀ ω, Monotone (St G S f · ω) := by
    intro f hf ω s t hst
    unfold St
    by_cases hω : ω ∈ G
    · simp only [hω, if_true]; exact hf ω hω (hmono ω hst)
    · simp [hω]
  have mA := (fairA hc hw hq hM).mart hc.ae hSst
  have mN := (fairN hc hw hq hM hv).mart hc.ae hSst
  have mAA := (fairAA hc hw hq hM).mart hc.ae hSst
  have mAN := (fairAN hc hw hq hM hv).mart hc.ae hSst
  have eAA : St G S (fun ω s => cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ)) =
      fun t ω => cc q ^ 2 * St G S (Al X w Wb e) t ω ^ 2 - St G S (Cp X) t ω := by
    funext t ω; unfold St Cp; split_ifs <;> simp
  have eAN : St G S (fun ω s => cc q * (Al X w Wb e ω s * Np X q w b Wb e v ω s) - (Gf (X ω) s v).im) =
      fun t ω => cc q * (St G S (Al X w Wb e) t ω * St G S (Np X q w b Wb e v) t ω) -
        St G S (fun ω s => (Gf (X ω) s v).im) t ω := by
    funext t ω; unfold St; split_ifs <;> simp
  rw [eAA] at mAA
  rw [eAN] at mAN
  have hle : ∀ {x C : ℝ}, |x| ≤ C → C ≤ K → |x| ≤ K := fun h1 h2 => h1.trans h2
  have key := ident (K := K) (ν := St G S (nu X w e)) mA mN mAA mAN rA.meas rN.meas rJ.meas hIm
    rC.meas rα.meas (fun t ω => hle (b1 ω t) (by linarith)) (fun t ω => hle (b2 ω t) (by linarith))
    (fun t ω => hle (b3 ω t) (by linarith))
    (fun t ω => by
      refine hle (C := M ^ 2) ?_ (by linarith)
      unfold St; split_ifs with hω
      · exact hIb ω hω _ (hminS t ω)
      · rw [abs_zero]; exact hM2)
    (fun t ω => hle (b4 ω t) (by linarith)) (fun t ω => hle (b5 ω t) (by linarith))
    (fun t ω => by
      refine hle (C := Cn) ?_ (by linarith)
      unfold St; split_ifs with hω
      · exact nu_bdd hw hM hc.toPre hω (hminS t ω)
      · rw [abs_zero]; exact hCn)
    hcc rA.St_cont rJ.St_cont hIstc rα.St_cont hCm (hcut fun ω hω => nu_mono hc.toPre hw hω)
    (fun ω s t hst => by
      by_cases hω : ω ∈ G
      · have h1 := inc_map (hc.val ω hω) hM1 (fun r hr => hη ω hω r (le_trans hr (hminS t ω)))
          (hmono ω hst) hv50
        have h2 := (Complex.abs_im_le_norm _).trans h1
        rw [Complex.sub_im] at h2
        have h3 := nu_sub hc.toPre hw hω (hmono ω hst)
        have h4 : 0 ≤ ∑ i, |rr w i| * |VV (X ω) w (min t (S ω)) i - VV (X ω) w (min s (S ω)) i| :=
          Finset.sum_nonneg fun i _ => by positivity
        have h5 := mul_nonneg (abs_nonneg (e ω)) (sub_nonneg.2 (width_mono (hc.val ω hω) (hmono ω hst)))
        have h6 := (abs_nonneg _).trans h2
        unfold St
        simp only [hω, if_true]
        have h7 : ((X ω).cap (min t (S ω)) : ℝ) - (X ω).cap (min s (S ω)) ≤
            nu X w e ω (min t (S ω)) - nu X w e ω (min s (S ω)) := by
          rw [h3]; unfold Cp; linarith
        refine h2.trans (h7.trans ?_)
        exact le_mul_of_one_le_left (h6.trans h7) (by linarith)
      · simp [St, hω])
    hIst
    (fun ω s t hst => by
      by_cases hω : ω ∈ G
      · unfold St
        simp only [hω, if_true]
        exact (inc_step hw hM hc.toPre hq hv50 hω (hmono ω hst) (hminS t ω)).trans
          (nu_step hw hM hc.toPre hω (hmono ω hst) (by linarith) (by linarith) (by linarith) _)
      · simp only [St, hω, if_false, sub_zero, mul_zero, zero_mul, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, le_refl])
  filter_upwards [key, hc.ae] with ω h1 hω t ht
  have h2 := h1 t
  rw [hI0 ω, sub_zero] at h2
  rw [St_eq hω ht, St_eq hω zero_le, St_eq hω ht, Gf_zero (hc.val ω hω) hv0] at h2
  linarith

end

end IGBlueprint.Lib.N29_4Fin
