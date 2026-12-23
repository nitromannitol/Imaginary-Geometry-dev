import IGBlueprint.Lib.N40_4FinCal
import IGBlueprint.Lib.N29_7FinScale

/-!
# Node 40.4: every lens between two ordered lines has a calibrated turn, and a scaled chart

`exists_calibrated`, `exists_occupied`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

/-- A passage which is a proper line with its normalized secant argument. -/
structure LineP (a : Passage) : Prop where
  line : ProperLine a.pos
  I : a.I = univ
  arg : a.arg = logSecants univ a.pos

theorem lineP_sheet {e : PlaneRay} (hf : Fine e) (p : Seed) (θ : ℝ) : LineP (sheets p θ e.sequence 0) := by
  obtain ⟨h1, -, h3⟩ := sheet_line hf p θ 0
  have h2 := sheet_zero hf p θ
  exact ⟨h2 ▸ hf.line, h1, by rw [h3, h2]; rfl⟩

variable {a c : Passage} {l : Lens}

/-- **One multiple of the full turn calibrates the turn of a lens on two different walls.** -/
theorem exists_calibrated (ha : LineP a) (hc : LineP c) (hac : Below a.pos c.pos) (hl : l.incident a c) :
    ∃ n : ℤ, (turnBy l n).calibrated a c := by
  obtain ⟨s₀, s₁, t₀, t₁, hcell, hen, hex, -⟩ := cell_of_incident ha.line hc.line hac hl
  obtain ⟨hL, τ, σ, hW⟩ := exists_walls (l := l) ha.line hc.line hl.1 hl.2.2
  have hT := hl.1.2.2.2.2
  have hends := exists_ends hl.1 hL hen hex
  have hPQ : lineArc a.pos s₀ ≠ lineArc a.pos s₁ := fun h =>
    hcell.slt.ne (lineArc_injOn ha.line hcell.s0I hcell.s1I h)
  obtain ⟨m, hm⟩ := exists_limit_ends hT hL.cont hL.inj hends hPQ
  have hτ : ∀ x > 0, l.liftMap (((1 : ℝ) * x : ℝ) : ℂ) = a.pos (τ x) := fun x hx => by rw [one_mul]; exact hW.right x hx
  have hσ : ∀ x > 0, l.liftMap (((-1 : ℝ) * x : ℝ) : ℂ) = c.pos (σ (-x)) := fun x hx => by
    rw [neg_one_mul]; exact hW.left (-x) (by linarith)
  have hσc : ContinuousOn (fun x => σ (-x)) (Ioi 0) := hW.lc.comp continuousOn_neg fun x hx => by
    show -x < 0; have : 0 < x := hx; linarith
  have hσm : StrictMonoOn (fun x => σ (-x)) (Ioi 0) := fun x hx y hy hxy => by
    have h1 : 0 < x := hx
    have h2 : 0 < y := hy
    exact hW.la (show -y < 0 by linarith) (show -x < 0 by linarith) (by linarith)
  obtain ⟨n, hn⟩ := side_offset ha.line hT (Or.inl rfl) hτ hW.rc hW.rm
  obtain ⟨n', hn'⟩ := side_offset hc.line hT (Or.inr rfl) hσ hσc hσm
  -- the two walls have the same value at the two ends
  obtain ⟨q, hq1, hq2⟩ := exists_between hcell.slt
  obtain ⟨M, hM1, hM2⟩ := exists_between hq2
  have hq0 : 0 < q := hcell.s0.trans_lt hq1
  have hM' : M < 1 := hM2.trans_le hcell.s1
  obtain ⟨K, hK⟩ := exists_rect ha.line hq0 hM1 hM'
  have v1 := side_value ha.line (Or.inl rfl) hτ hn hcell.s0 hcell.s1 hends hm hq0 hM1 hM' hq1 hM2 hK
  obtain ⟨q', hq1', hq2'⟩ := exists_between hcell.tlt
  obtain ⟨M', hM1', hM2'⟩ := exists_between hq2'
  have hq0' : 0 < q' := hcell.t0.trans_lt hq1'
  have hM'' : M' < 1 := hM2'.trans_le hcell.t1
  obtain ⟨K', hK'⟩ := exists_rect hc.line hq0' hM1' hM''
  have v2 := side_value hc.line (Or.inr rfl) hσ hn' hcell.t0 hcell.t1
    (by rw [← hcell.opening, ← hcell.closing]; exact hends) hm hq0' hM1' hM'' hq1' hM2' hK'
  have v3 : K (s₀, s₁) = K' (t₀, t₁) := by
    rw [hK.turn ha.line hq0 hM1 hM' ⟨hcell.s0, hq1.le⟩ ⟨hM2.le, hcell.s1⟩,
      hK'.turn hc.line hq0' hM1' hM'' ⟨hcell.t0, hq1'.le⟩ ⟨hM2'.le, hcell.t1⟩, ← hcell.closing,
      turn_cell ha.line hc.line hac hcell]
  have hnn : (n : ℝ) * (2 * π) = n' * (2 * π) := by linarith
  refine ⟨n, ?_, ?_⟩
  · intro s _ t _ hst x hx y hy hxs hyt
    rw [mem_ray.1] at hx hy
    have h1 := ha.line.inj ((hW.right x hx).symm.trans hxs)
    have h2 := ha.line.inj ((hW.right y hy).symm.trans hyt)
    subst h1 h2
    have h3 := hn x y hx ((hW.rm.lt_iff_lt hx hy).1 hst)
    rw [one_mul, one_mul, ofReal_one, Complex.arg_one, add_zero] at h3
    rw [ha.arg]
    show _ = l.turn x y - n * (2 * π) + Side.right.select π 0
    rw [h3]; simp [Side.select]
  · intro s _ t _ hst x hx y hy hxs hyt
    rw [mem_ray.2] at hx hy
    have h1 := hc.line.inj ((hW.left x hx).symm.trans hxs)
    have h2 := hc.line.inj ((hW.left y hy).symm.trans hyt)
    subst h1 h2
    have hyx : y < x := (hW.la.lt_iff_gt hx hy).1 hst
    have h3 := hn' (-x) (-y) (by linarith) (by linarith)
    have hp : (((-1 : ℝ) : ℝ) : ℂ).arg = π := Complex.arg_ofReal_of_neg (by norm_num)
    rw [neg_one_mul, neg_one_mul, neg_neg, neg_neg, hp] at h3
    rw [hc.arg]
    show _ = l.turn x y - n * (2 * π) + Side.left.select π 0
    have h4 : Side.left.select π 0 = π := by simp [Side.select]
    rw [h4]; linarith

theorem calibrated_dil {r : ℝ} (hr : 0 < r) (h : l.calibrated a c) : (dil l r).calibrated a c :=
  ⟨agrees_dil hr h.1, agrees_dil hr h.2⟩

/-- **Every lens between two ordered lines has a calibrated turn and a chart of the chosen scale.** -/
theorem exists_occupied (ha : LineP a) (hc : LineP c) (hac : Below a.pos c.pos) (hl : l.incident a c) :
    ∃ j : Lens, j.incident a c ∧ j.calibrated a c ∧ j.dom = l.dom ∧ j.scaled := by
  obtain ⟨n, hn⟩ := exists_calibrated ha hc hac hl
  have hi := incident_turnBy hl n
  set k := turnBy l n with hk
  obtain ⟨hL, -⟩ := exists_walls (l := k) ha.line hc.line hi.1 hi.2.2
  have hd : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)
  have hne : {i | planeList i ∈ k.physical}.Nonempty := by
    obtain ⟨i, hi⟩ := hd.exists_mem_open (physical_open k)
      ⟨_, mem_image_of_mem _ (hL.maps (show I ∈ H by show 0 < I.im; simp))⟩
    exact ⟨i, hi⟩
  obtain ⟨w, hw, hwe⟩ := Nat.sInf_mem hne
  obtain ⟨z, hz, rfl⟩ := hL.surj hw
  have hz0 : z ≠ 0 := fun h => by
    have : 0 < z.im := hz
    rw [h] at this; simp at this
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨dil k ‖z‖, incident_dil hr hi, calibrated_dil hr hn, rfl, (‖z‖⁻¹ : ℝ) * z, ?_, ?_, ?_⟩
  · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    have : 0 < z.im := hz
    rw [Complex.im_ofReal_mul]; positivity
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · show cexp ((dil k ‖z‖).liftMap _) = _
    rw [liftMap_dil, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one, one_mul]
    exact hwe

end IGBlueprint.Lib.N40_4Fin
