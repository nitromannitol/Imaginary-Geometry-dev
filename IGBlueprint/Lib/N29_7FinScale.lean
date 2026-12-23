import IGBlueprint.Lib.N29_7FinCell

/-! Every lens has a calibrated turn, and a chart of the chosen scale. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay} {l : Lens} {a c : Passage} {F : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ}

/-- A time at which a long part of both walls is drawn and the lens is not swallowed. -/
theorem Cellmap.exists_time (C : Cellmap e F τ σ T) (hslit : ∀ z ∈ H, ∀ t, cexp (F z) ≠ e.η t)
    {R : ℝ} (hR : 0 < R) : ∃ s, Adm e F s ∧ ∀ x : ℝ, x ≠ 0 → |x| ≤ R → x ∈ Ws τ σ s := by
  have h1 : max (τ R) (σ (-R)) < max (τ (R + 1)) (σ (-(R + 1))) := by
    refine max_lt_max ?_ ?_
    · exact C.wall.rm (show (0 : ℝ) < R from hR) (show (0 : ℝ) < R + 1 by linarith) (by linarith)
    · exact C.wall.la (show -(R + 1) < (0 : ℝ) by linarith) (show -R < (0 : ℝ) by linarith) (by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_between h1
  refine ⟨s, C.adm hslit ?_, fun x hx0 hxR => ?_⟩
  · rcases lt_max_iff.1 hs2 with h | h
    · exact Or.inl ⟨R + 1, by linarith, h⟩
    · exact Or.inr ⟨-(R + 1), by linarith, h⟩
  · rw [abs_le] at hxR
    rcases lt_or_gt_of_ne hx0 with h | h
    · refine Or.inr ⟨h, ((C.wall.la.antitoneOn (show -R < (0 : ℝ) by linarith) h hxR.1).trans (le_max_right _ _)).trans_lt hs1⟩
    · refine Or.inl ⟨h, ((C.wall.rm.monotoneOn h (show (0 : ℝ) < R from hR) hxR.2).trans (le_max_left _ _)).trans_lt hs1⟩

/-- **One multiple of the full turn calibrates the turn on both walls.** -/
theorem Cellmap.exists_calib (C : Cellmap e F τ σ T) (hslit : ∀ z ∈ H, ∀ t, cexp (F z) ≠ e.η t) :
    ∃ n : ℤ, Calib e τ σ fun z w => T z w - n * (2 * π) := by
  -- the offset on a bounded part of the walls
  have hR : ∀ R : ℝ, 0 < R → ∃ n : ℤ,
      (∀ u v : ℝ, 0 < u → u < v → v ≤ R → T u v - arc e (τ u) (τ v) = n * (2 * π)) ∧
      ∀ u v : ℝ, u < v → v < 0 → -R ≤ u → T u v - (arc e (σ v) (σ u) - π) = n * (2 * π) := by
    intro R hR
    obtain ⟨s, hA, hs⟩ := C.exists_time hslit hR
    obtain ⟨g, c⟩ := C.chart hA
    obtain ⟨n, hn⟩ := exists_offset C c
    have hr : ∀ u : ℝ, 0 < u → u ≤ R → u ∈ Wr τ s := fun u h0 h1 => by
      rcases hs u h0.ne' (by rwa [abs_of_pos h0]) with h | h
      · exact h
      · exact absurd h.1 (not_lt.2 h0.le)
    have hl : ∀ u : ℝ, u < 0 → -R ≤ u → u ∈ Wl σ s := fun u h0 h1 => by
      rcases hs u h0.ne (by rw [abs_of_neg h0]; linarith) with h | h
      · exact absurd h.1 (not_lt.2 h0.le)
      · exact h
    refine ⟨n, fun u v hu huv hv => ?_, fun u v huv hv hu => ?_⟩
    · have hu' := hr u hu (huv.le.trans hv)
      have hv' := hr v (hu.trans huv) hv
      rw [← lam_right C c hu' hv' huv]
      exact hn u (Or.inl hu') v (Or.inl hv') huv
    · have hu' := hl u (huv.trans hv) hu
      have hv' := hl v hv (hu.trans huv.le)
      rw [← lam_left C c hu' hv' huv]
      exact hn u (Or.inr hu') v (Or.inr hv') huv
  obtain ⟨n, hn1, -⟩ := hR 1 one_pos
  have hsame : ∀ R ≥ (1 : ℝ), ∀ m : ℤ, (∀ u v : ℝ, 0 < u → u < v → v ≤ R → T u v - arc e (τ u) (τ v) = m * (2 * π)) →
      (m : ℝ) * (2 * π) = n * (2 * π) := by
    intro R hR m hm
    have h1 := hn1 (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
    have h2 := hm (1 / 2) 1 (by norm_num) (by norm_num) hR
    linarith
  refine ⟨n, fun u v hu huv => ?_, fun u v huv hv => ?_⟩
  · obtain ⟨m, hm, -⟩ := hR (max 1 v) (by positivity)
    have h1 := hsame _ (le_max_left _ _) m hm
    have h2 := hm u v hu huv (le_max_right _ _)
    linarith
  · obtain ⟨m, hm, hm'⟩ := hR (max 1 (-u)) (by positivity)
    have h1 := hsame _ (le_max_left _ _) m hm
    have h2 := hm' u v huv hv (by linarith [le_max_right 1 (-u)])
    linarith

theorem pairLift_sub {S : Set ℂ} (h : PairLift S F T) (n : ℤ) : PairLift S F fun z w => T z w - n * (2 * π) := by
  refine ⟨h.1.sub continuousOn_const, fun z hz w hw hzw => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 z hz w hw hzw
  refine ⟨⟨h1.1, ?_⟩, congrArg (· - (n : ℝ) * (2 * π)) h2⟩
  have h3 := h1.2
  have h4 : cis (T z w - n * (2 * π)) = cis (T z w) := by
    have := N26_1Fin.cis_add_turns (T z w) (-n)
    unfold fullTurn at this
    rw [← this]; congr 1; push_cast; ring
  rw [h4]; exact h3

/-- The lens with its turn changed by full turns. -/
def turnBy (l : Lens) (n : ℤ) : Lens := ⟨l.dom, l.chart, fun z w => l.turn z w - n * (2 * π)⟩

theorem incident_turnBy (hl : l.incident a c) (n : ℤ) : (turnBy l n).incident a c :=
  ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2.1, hl.1.2.2.2.1, pairLift_sub hl.1.2.2.2.2 n⟩, hl.2.1, hl.2.2⟩

/-- The logarithmic half of node 29.5 used here: the gap avoids the ray. -/
theorem slit_of_partition {b : Passage} (hf : Fine e) (p : Seed) (θ : ℝ)
    (hP : logPartition (sheets p θ e.sequence 0) b (sheets p θ e.sequence 1))
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    (∀ z ∈ H, ∀ t, cexp (l.liftMap z) ≠ e.η t) ∧ InjOn (cexp ∘ l.liftMap) H := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hf p θ hl
  have hbij := hP.2.2.2.1
  have hsub : points l.dom ⊆ (sheets p θ e.sequence 0).gapRegion (sheets p θ e.sequence 1) := by
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz]; exact connectedComponentIn_subset _ _
  refine ⟨fun z hz t h => ?_, ?_⟩
  · have h1 := hbij.mapsTo (hsub (hL.maps hz))
    refine h1 (mem_insert_of_mem _ ⟨e.tipLog t, ?_, ?_⟩)
    · rw [sheet_zero hf]; exact mem_range_self _
    · rw [hf.exp]; exact h.symm
  · exact (hbij.injOn.mono hsub).comp (C.inj.mono H_sub) hL.maps

/-- **Every lens carries a calibrated turn.** -/
theorem exists_based {b : Passage} (hf : Fine e) (p : Seed) (θ : ℝ)
    (hP : logPartition (sheets p θ e.sequence 0) b (sheets p θ e.sequence 1))
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    ∃ n : ℤ, (turnBy l n).based p θ e.sequence := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hf p θ hl
  obtain ⟨n, hn⟩ := C.exists_calib (slit_of_partition hf p θ hP hl).1
  refine ⟨n, incident_turnBy hl n, ?_⟩
  have C' : Cellmap e l.liftMap τ σ (fun z w => l.turn z w - n * (2 * π)) :=
    ⟨C.fine, C.diff, C.cont, C.inj, C.wall, pairLift_sub C.turn n⟩
  exact (calibrated_iff (l := turnBy l n) hf p θ C' rfl rfl).2 hn

/-! ### Change of scale -/

/-- The lens with the chart of another scale. -/
def dil (l : Lens) (r : ℝ) : Lens :=
  ⟨l.dom, fun z => l.chart (dilation r z), fun z w => l.turn (r * z) (r * w)⟩

theorem dil_pt (r : ℝ) (z : ℂ) : (dil l r).chart (pt z) = l.chart (pt (r * z)) := by
  show l.chart (dilation r (pt z)) = _
  rw [PocketExist.dilation_pt]

theorem liftMap_dil (r : ℝ) (z : ℂ) : (dil l r).liftMap z = l.liftMap (r * z) := by
  show unpack ((dil l r).chart (pt z)) = _
  rw [dil_pt]; rfl

theorem mul_clH {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closure H \ {0}) : (r : ℂ) * z ∈ closure H \ {0} := by
  refine ⟨mem_clH.2 ?_, ?_⟩
  · have := mem_clH.1 hz.1
    rw [Complex.im_ofReal_mul]; positivity
  · exact mul_ne_zero (by exact_mod_cast hr.ne') hz.2

theorem continuous_dilation {r : ℝ} (hr : 0 < r) : Continuous (dilation r) := by
  rw [N17_2Chart.dilation_eq]; exact N17_2Chart.continuous_aff hr 0

theorem valid_dil {r : ℝ} (hr : 0 < r) (hv : l.valid) : (dil l r).valid := by
  obtain ⟨⟨hH, hU, hbij, hcont, hdiff⟩, h2, h3, h4, h5⟩ := hv
  have hdc := continuous_dilation hr
  have hbijd : BijOn (dilation r) half half := ⟨PocketExist.mapsTo_dil hr, (PocketExist.injective_dil hr).injOn,
    (PocketExist.image_dil_half hr).symm.subset⟩
  have himg : dilation r '' closure half = closure half := by
    refine (PocketExist.mapsTo_dil_closure hr).image_subset.antisymm fun z hz => ?_
    exact ⟨dilation r⁻¹ z, PocketExist.mapsTo_dil_closure (inv_pos.2 hr) hz, PocketExist.dilation_inv hr z⟩
  have hbijc : BijOn (dilation r) (closure half) (closure half) :=
    ⟨PocketExist.mapsTo_dil_closure hr, (PocketExist.injective_dil hr).injOn, himg.symm.subset⟩
  refine ⟨⟨hH, hU, hbij.comp hbijd, hcont.comp hdc.continuousOn (PocketExist.mapsTo_dil hr), fun z hz hne => ?_⟩,
    h2.comp (PocketExist.mapsTo_dil hr), h3.comp hdc.continuousOn (PocketExist.mapsTo_dil_closure hr),
    h4.comp hbijc, ?_, fun z hz w hw hzw => ?_⟩
  · have hz' : pt ((r : ℂ) * z) ∈ half := by rw [← PocketExist.dilation_pt]; exact PocketExist.mapsTo_dil hr hz
    have hc : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) z := differentiableAt_id.const_mul _
    have he : localCoord (pt ∘ unpack ∘ (dil l r).chart) =
        fun w => localCoord (pt ∘ unpack ∘ l.chart) ((r : ℂ) * w) := by
      funext w
      show value (pt (unpack ((dil l r).chart (pt w)))) = value (pt (unpack (l.chart (pt ((r : ℂ) * w)))))
      rw [dil_pt]
    rw [he]
    exact (hdiff _ hz' (OnePoint.coe_ne_infty _)).comp z hc
  · refine h5.1.comp (by fun_prop : Continuous fun q : ℂ × ℂ => ((r : ℂ) * q.1, (r : ℂ) * q.2)).continuousOn ?_
    rintro ⟨z, w⟩ ⟨hz, hw, hzw⟩
    exact ⟨mul_clH hr hz, mul_clH hr hw, fun h => hzw (mul_left_cancel₀ (by exact_mod_cast hr.ne') h)⟩
  · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    obtain ⟨⟨h6, h7⟩, h8⟩ := h5.2 _ (mul_clH hr hz) _ (mul_clH hr hw) fun h => hzw (mul_left_cancel₀ hr0 h)
    refine ⟨?_, h8⟩
    rw [liftMap_dil, liftMap_dil]
    set q := (l.liftMap (r * w) - l.liftMap (r * z)) / (r * w - r * z) with hq
    have h9 : (l.liftMap (r * w) - l.liftMap (r * z)) / (w - z) = r * q := by
      have : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
      rw [hq, ← mul_sub]; field_simp
    refine ⟨by rw [h9]; exact mul_ne_zero hr0 h6, ?_⟩
    rw [h9, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    push_cast
    rw [mul_assoc]
    congr 1

theorem incident_dil {r : ℝ} (hr : 0 < r) (hl : l.incident a c) : (dil l r).incident a c := by
  obtain ⟨hv, hc, h1, h2, h3, h4⟩ := hl
  have he : (dil l r).entry = l.entry := by
    show (dil l r).chart (pt 0) = l.chart (pt 0)
    rw [dil_pt, mul_zero]
  have hx : (dil l r).exit = l.exit := rfl
  have hb : ∀ s : Side, bank (dil l r).chart s = bank l.chart s := fun s => by
    unfold bank
    show (l.chart ∘ dilation r) '' s.physicalRay = _
    rw [image_comp, PocketExist.image_dil_ray hr]
  refine ⟨valid_dil hr hv, hc, ?_, ?_, ?_, ?_⟩
  · rw [he, hx]; exact h1
  · rw [he, hx]; exact h2
  · rw [he, hx, hb]; exact h3
  · rw [he, hx, hb]; exact h4

theorem agrees_dil {r : ℝ} (hr : 0 < r) {s : Side} (h : l.agrees a s) : (dil l r).agrees a s := by
  have hm : ∀ {x : ℝ}, x ∈ s.ray → r * x ∈ s.ray := fun {x} hx => by
    have : 0 < s.sign * x := hx
    show 0 < s.sign * (r * x)
    nlinarith
  intro u hu v hv huv x hx y hy h1 h2
  rw [liftMap_dil, ← ofReal_mul] at h1 h2
  have := h u hu v hv huv (r * x) (hm hx) (r * y) (hm hy) h1 h2
  rw [this]
  show _ = l.turn (r * x) (r * y) + _
  push_cast; rfl

theorem based_dil {r : ℝ} (hr : 0 < r) {p : Seed} {θ : ℝ} {γ : Ray} (h : l.based p θ γ) : (dil l r).based p θ γ :=
  ⟨incident_dil hr h.1, agrees_dil hr h.2.1, agrees_dil hr h.2.2⟩

theorem physical_open (l : Lens) : IsOpen l.physical := Complex.isOpenMap_exp _ l.dom.isOpen

/-- **Every based lens has a chart of the chosen scale.** -/
theorem exists_scaled {p : Seed} {θ : ℝ} {γ : Ray} (hL : LiftOK l) (h : l.based p θ γ) :
    ∃ j : Lens, j.based p θ γ ∧ j.dom = l.dom ∧ j.scaled := by
  have hd : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)
  have hne : {i | planeList i ∈ l.physical}.Nonempty := by
    obtain ⟨i, hi⟩ := hd.exists_mem_open (physical_open l) ⟨_, mem_image_of_mem _ (hL.maps (show I ∈ H by show 0 < I.im; simp))⟩
    exact ⟨i, hi⟩
  obtain ⟨w, hw, hwe⟩ := Nat.sInf_mem hne
  obtain ⟨z, hz, rfl⟩ := hL.surj hw
  have hz0 : z ≠ 0 := fun h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨dil l ‖z‖, based_dil hr h, rfl, (‖z‖⁻¹ : ℝ) * z, ?_, ?_, ?_⟩
  · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    have : 0 < z.im := hz
    rw [Complex.im_ofReal_mul]; positivity
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · show cexp ((dil l ‖z‖).liftMap _) = _
    rw [liftMap_dil, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one, one_mul]
    exact hwe

end IGBlueprint.Lib.N29_7Fin
