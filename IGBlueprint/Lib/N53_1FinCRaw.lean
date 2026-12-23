import IGBlueprint.Lib.N53_1FinInt

/-!
# Node 53.1, `CutStep`: the strip path up to the stop of the chord

`raw_eq`: the strip path up to the entry of a cell, joined with the image of a beginning of the chord of the cell, is a beginning of the strip path, and its
physical image is the physical past of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (pk pk_mem)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens} {σ : ℝ}

theorem ofFun_trace {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : (Curve.ofFun F).trace = F '' Icc 0 1 := by
  obtain ⟨χ, h⟩ := N62_7Fin.exists_clocked hF
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surj ht
    exact ⟨u, hu, (h.run u hu).symm⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, h.maps hu, h.run u hu⟩

/-- The trace of a beginning. -/
theorem scale_trace {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {β : ℝ} (hβ : β ∈ Ioc (0:ℝ) 1) : (Curve.ofFun fun s => F (β * s)).trace = F '' Icc 0 β := by
  have hm : MapsTo (fun s : ℝ => β * s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨mul_nonneg hβ.1.le hs.1, (mul_le_of_le_one_right hβ.1.le hs.2).trans hβ.2⟩
  refine (ofFun_trace (hF.comp (by fun_prop) hm)).trans ?_
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨β * s, ⟨(hm hs).1, mul_le_of_le_one_right hβ.1.le hs.2⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u / β, ⟨div_nonneg hu.1 hβ.1.le, (div_le_one hβ.1).2 hu.2⟩, by simp only [Function.comp, mul_div_cancel₀ _ hβ.1.ne']⟩

theorem raw_eq (R : Run a c T B φ S) (hl : l ∈ T) (hσ : σ ∈ Ioo (0:ℝ) 1) :
    (((strip S).through {l.exit}).join (((B l).part 0 σ).map (l.chart ∘ exchange))).Prefix (strip S) ∧
      ((((strip S).through {l.exit}).join (((B l).part 0 σ).map (l.chart ∘ exchange))).map expPacked).trace =
        estp S '' Icc 0 (Real.sigmoid (φ l σ)) := by
  have hσI := Ioo_subset_Icc_self hσ
  obtain ⟨s₀, s₁, t₀, t₁, -, W, -⟩ := exists_wal R.str R.inc R.all R.one
  obtain ⟨P, hP⟩ := R.exists_pos W
  obtain ⟨χ, hX⟩ := R.exists_ck
  set X := strip S with hXd
  set F : ℝ → Sph := fun u => pt (stp S u) with hF
  set α := Real.sigmoid (φ l 0) with hα
  set β := Real.sigmoid (φ l σ) with hβ
  have hαβ : α < β := R.sig_mono hl i0 hσI hσ.1
  have hαI : α ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (sig_mem _)
  have hβI : β ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (sig_mem _)
  have hsub : Icc α β ⊆ Icc 0 1 := Icc_subset_Icc hαI.1 hβI.2
  have i0' : (0:ℝ) ∈ Icc (0:ℝ) 1 := i0
  have hα0 : 0 < χ α := hX.zero ▸ hX.mono i0' hαI (sig_mem _).1
  have hχ : χ α < χ β := hX.mono hαI hβI hαβ
  have hβ0 := hα0.trans hχ
  have hmσ : ∀ s ∈ Icc (0:ℝ) 1, σ * s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨mul_nonneg hσ.1.le hs.1, (mul_le_of_le_one_right hσ.1.le hs.2).trans hσ.2.le⟩
  have hF' : ContinuousOn F (Icc 0 1) := R.cF
  have hd : 0 < β - α := by linarith
  -- the piece in the lens
  have e1 : ((B l).part 0 σ).map (l.chart ∘ exchange) = X.part (χ α) (χ β) := by
    rw [N47_2Fin.part_of (G := F) hαβ.le (hX.cont.mono hsub) (hX.mono.monotoneOn.mono hsub) fun t ht => hX.run t (hsub ht)]
    refine N62_7Fin.ofFun_reparam (φ := fun s => (Real.sigmoid (φ l (σ * s)) - α) / (β - α)) ?_ ⟨?_, ?_, ?_⟩ fun s hs => ?_
    · refine hF'.comp (by fun_prop) fun s hs => hsub ⟨?_, ?_⟩
      · nlinarith [hs.1]
      · nlinarith [hs.2]
    · intro s hs s' hs' h
      exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.sigmoid_monotone ((R.mono l hl).monotoneOn (hmσ s hs) (hmσ s' hs')
        (mul_le_mul_of_nonneg_left h hσ.1.le))) _) hd.le
    · intro s hs
      have g1 := Real.sigmoid_monotone ((R.mono l hl).monotoneOn i0 (hmσ s hs) (hmσ s hs).1)
      have g2 := Real.sigmoid_monotone ((R.mono l hl).monotoneOn (hmσ s hs) hσI (mul_le_of_le_one_right hσ.1.le hs.2))
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · have hc : ContinuousOn (fun s => (Real.sigmoid (φ l (σ * s)) - α) / (β - α)) (Icc 0 1) :=
        ((continuous_sigmoid.comp_continuousOn ((R.cont l hl).comp (by fun_prop) hmσ)).sub continuousOn_const).div_const _
      have h := intermediate_value_Icc zero_le_one hc
      simp only [mul_zero, mul_one] at h
      rw [← hα, ← hβ, sub_self, zero_div, div_self hd.ne'] at h
      exact h
    · show F (α + (β - α) * ((Real.sigmoid (φ l (σ * s)) - α) / (β - α))) = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      show _ = l.chart (exchange (((B l).part 0 σ).run s))
      rw [N1_1.part_run _ hσI hs]
      exact R.stp_lens hl (hmσ s hs)
  -- the beginning
  have e2 : X.through {l.exit} = X.part 0 (χ α) := by
    unfold Curve.through; rw [R.first_exit W hP hX hl]
  -- the join
  set t := χ β with ht
  have htI : t ∈ Icc (0:ℝ) 1 := hX.maps hβI
  set τ := χ α / t with hτ
  have hτI : τ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hα0 hβ0, (div_lt_one hβ0).2 hχ⟩
  have htτ : t * τ = χ α := mul_div_cancel₀ _ hβ0.ne'
  have f1 : (X.part 0 t).part 0 τ = X.part 0 (χ α) := by rw [N1_1.part_part X htI (Ioo_subset_Icc_self hτI), htτ]
  have f2 : (X.part 0 t).part τ 1 = X.part (χ α) t := by
    refine N1_2.ofFun_congr fun s hs => ?_
    have h1 : τ + (1 - τ) * s ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [hs.1, hτI.1, hτI.2], by nlinarith [hs.2, hτI.1, hτI.2]⟩
    rw [N1_1.part_run X htI h1]
    congr 1
    rw [mul_add, htτ, ← mul_assoc, mul_sub, htτ, mul_one]
  have hne : (X.part 0 t).run τ ≠ (X.part 0 t).run 1 := by
    rw [N1_1.part_run X htI (Ioo_subset_Icc_self hτI), N1_1.part_run X htI i1, htτ, mul_one, hX.run α hαI, hX.run β hβI]
    show pt (stp S α) ≠ pt (stp S β)
    rw [R.stp_lens hl i0, R.stp_lens hl hσI, (R.ch l hl).st]
    intro e
    have h1 := (R.inc l hl).1.2.2.2.1.injOn (exch_closure ((R.ch l hl).st ▸ (R.ch l hl).sub ⟨0, i0, rfl⟩))
      (exch_closure ((R.ch l hl).sub ⟨σ, hσI, rfl⟩)) e
    refine (R.ch l hl).st' σ ⟨hσ.1, hσ.2.le⟩ ?_
    rw [← N3_2.exchange_exchange ((B l).run σ), ← h1, N3_2.exchange_exchange]
  have hL : 0 < N1_1.Lc (X.part 0 t) := by
    refine N1_1.Lc_pos_of_ne ?_
    show (X.part 0 t).run 0 ≠ (X.part 0 t).run 1
    rw [N1_1.part_run X htI i0, N1_1.part_run X htI i1, mul_one, mul_zero, hX.run β hβI, ← hX.zero, hX.run 0 i0]
    show pt (stp S 0) ≠ pt (stp S β)
    rw [stp_zero, stp_mid S (sig_mem _)]
    intro e
    exact N29_5Fin.one_notMem_Diam (OnePoint.coe_injective e ▸ pk_mem _)
  have hj := N1_1J.join_part (X.part 0 t) hτI hL hne
  rw [f1, f2] at hj
  rw [e1, e2, hj]
  refine ⟨⟨t, htI, rfl⟩, ?_⟩
  have e3 : X.part 0 t = Curve.ofFun fun s => F (β * s) := by
    have h := N47_2Fin.part_of (d := X) (G := F) (σ := χ) (a := 0) (b := β) hβI.1 (hX.cont.mono (Icc_subset_Icc_right hβI.2))
      (hX.mono.monotoneOn.mono (Icc_subset_Icc_right hβI.2)) fun t ht => hX.run t ⟨ht.1, ht.2.trans hβI.2⟩
    rw [hX.zero] at h
    rw [h]; simp only [zero_add, sub_zero]
  have hm : MapsTo (fun s : ℝ => β * s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨mul_nonneg hβI.1 hs.1, (mul_le_of_le_one_right hβI.1 hs.2).trans hβI.2⟩
  have hc : ContinuousOn (fun s : ℝ => β * s) (Icc 0 1) := by fun_prop
  have hE : ContinuousOn (fun s => estp S (β * s)) (Icc 0 1) := (estp_cont R.cS R.top R.bot).comp hc hm
  rw [e3, N62_7Fin.map_ofFun (F := fun s => F (β * s)) (P := expPacked) (hF'.comp hc hm) hE]
  exact scale_trace (estp_cont R.cS R.top R.bot) ⟨(sig_mem _).1, hβI.2⟩

end IGBlueprint.Lib.N53_1Fin
