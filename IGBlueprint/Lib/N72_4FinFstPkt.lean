import IGBlueprint.Lib.N72_4FinFstEmb
import IGBlueprint.Lib.N72_4FinFstWin

/-!
# Node 72.4, part 5: the chart of the pocket of the first line

`pkt_emb`: the chart of the pocket, seen from the base point and moved to the root of the first line, is an embedding (`Emb`). `pkt_in`, `pkt_rim`: which sets it covers. `frd_fld`: the turned
field of the pocket is the field in this chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (mvf mvf_move)
open QuantumZipper (Hbar)

variable {k b r μ ρ : ℝ} {q : Pocket} {c : Curve}

/-- The chart of the pocket, from the base point `ρ`, moved by `x₀`. -/
def pkw (q : Pocket) (ρ x₀ : ℝ) (z : ℂ) : ℂ := qch q ρ z + (x₀ : ℂ)

theorem shift_bar {z : ℂ} (hz : z ∈ Hbar) (ρ : ℝ) : pt (z + (ρ:ℂ)) ∈ closure half := N4_5.pt_mem_closure_half (by
  have h : 0 ≤ z.im := hz
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h)

/-- The chart is finite on the closed half-plane. -/
theorem pkt_fin (hS : Sees r μ c q ρ) (hcs : c.Simple) (hcp : c.run 1 = pole) {ζ : ℂ} (hζ : 0 ≤ ζ.im) : q.chart (pt ζ) ≠ pole := by
  obtain ⟨-, -, hmaps, -, hreal⟩ := N5_2L.pocket_chart hS.pock
  have h1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hlt : ∀ s : ℝ, 0 ≤ s → s < 1 → c.run s ≠ pole := fun s h0 h2 h3 => h2.ne (hcs ⟨h0, h2.le⟩ h1 (h3.trans hcp.symm))
  have hq := hS.pock
  rcases hζ.lt_or_eq with h | h
  · obtain ⟨w, -, hw⟩ := hmaps ⟨ζ, h, rfl⟩
    rw [← hw]; exact OnePoint.coe_ne_infty _
  have e : pt ζ = realPt ζ.re := congrArg pt (Complex.ext rfl h.symm)
  rw [e]
  rcases lt_trichotomy ζ.re 0 with h2 | h2 | h2
  · have h5 : q.chart (realPt ζ.re) ∈ bank q.chart q.side.opp := by
      refine ⟨_, ⟨ζ.re, ?_, rfl⟩, rfl⟩
      rw [hS.side]
      show 0 < (-1:ℝ) * ζ.re
      linarith
    have h7 : (q.arc c).openTrace = c.run '' Ioo q.first q.last := N15_1.openTrace_part' hcs hq.1 hq.2.1 hq.2.2.1
    rw [hq.2.2.2.2.2.2.2.1, h7] at h5
    obtain ⟨u, hu, h6⟩ := h5
    rw [← h6]
    exact hlt u (hq.1.trans hu.1.le) (hu.2.trans_le hq.2.2.1)
  · have e3 : realPt ζ.re = pt 0 := by rw [h2]; simp [realPt]
    rw [e3, N5_3Fin.chart_zero hq]
    exact hlt _ hq.1 (hq.2.1.trans_le hq.2.2.1)
  · rw [hreal _ (hS.ray h2)]; exact OnePoint.coe_ne_infty _

theorem pkt_val (hS : Sees r μ c q ρ) (hcs : c.Simple) (hcp : c.run 1 = pole) {z : ℂ} (hz : z ∈ Hbar) (x₀ : ℝ) :
    pt (pkw q ρ x₀ z) = translate (x₀:ℂ) (q.chart (translate (ρ:ℂ) (pt z))) := by
  have h1 : q.chart (pt (z + (ρ:ℂ))) ≠ pole := pkt_fin hS hcs hcp (by
    have h : 0 ≤ z.im := hz
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h)
  show pt (value (q.chart (pt (z + (ρ:ℂ)))) + (x₀:ℂ)) = translate (x₀:ℂ) (q.chart (pt (z + (ρ:ℂ))))
  conv_rhs => rw [← N4_5.pt_value' h1]
  rfl

theorem pkt_emb (hS : Sees r μ c q ρ) (hcs : c.Simple) (hcp : c.run 1 = pole) (x₀ : ℝ) : Emb (pkw q ρ x₀) (qar q ρ) := by
  obtain ⟨g1, g2, g3, g4, -⟩ := frd_pull (k := 1) (b := 0) (ρ := ρ) hS.pock 0
  refine ⟨g1.add_const _, fun z hz => ?_, ⟨g4, fun z hz => ?_⟩,
    fun w => value (InverseOn q.chart (closure half) (pt (w - (x₀:ℂ)))) - (ρ:ℂ), ?_, fun z hz => ?_⟩
  · have h : (0:ℝ) < (qch q ρ z).im := g3 hz
    show (0:ℝ) < (qch q ρ z + (x₀:ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h
  · have h1 : deriv (pkw q ρ x₀) z = deriv (localCoord q.chart) (z + (ρ:ℂ)) := by
      show deriv (fun y => qch q ρ y + (x₀:ℂ)) z = _
      rw [deriv_add_const]; exact deriv_comp_add_const _ _ _
    rw [h1]
    exact hS.pock.2.2.2.2.2.2.2.2.2.1.2 _ (N5_2Fin.shift_mapsTo ρ hz)
  · refine ContinuousOn.sub ?_ continuousOn_const
    rintro _ ⟨z, hz, rfl⟩
    have e : ∀ y ∈ Hbar, pt (pkw q ρ x₀ y - (x₀:ℂ)) = q.chart (pt (y + (ρ:ℂ))) := fun y hy => by
      have := pkt_val hS hcs hcp hy 0
      rw [show pkw q ρ x₀ y - (x₀:ℂ) = pkw q ρ 0 y by unfold pkw; simp, this]
      rw [show translate ((0:ℝ):ℂ) (q.chart (translate (ρ:ℂ) (pt y))) = q.chart (translate (ρ:ℂ) (pt y)) from ?_]
      · rfl
      · induction q.chart (translate (ρ:ℂ) (pt y)) using OnePoint.rec with
        | infty => rfl
        | coe w => show pt (w + ((0:ℝ):ℂ)) = pt w; rw [Complex.ofReal_zero, add_zero]
    have hi : InverseOn q.chart (closure half) (pt (pkw q ρ x₀ z - (x₀:ℂ))) = pt (z + (ρ:ℂ)) := by
      rw [e z hz]; exact N6_6Branch.inverse_at hS.pock (shift_bar hz ρ)
    have h2 : ContinuousOn (fun w : ℂ => InverseOn q.chart (closure half) (pt (w - (x₀:ℂ)))) (pkw q ρ x₀ '' Hbar) := by
      refine (N6_6Branch.inverse_continuous hS.pock).comp ((OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ => w - (x₀:ℂ))).continuousOn) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← N6_6Branch.closed_image hS.pock]
      exact ⟨_, shift_bar hy ρ, (e y hy).symm⟩
    have h3 : ContinuousAt value (InverseOn q.chart (closure half) (pt (pkw q ρ x₀ z - (x₀:ℂ)))) := by
      rw [hi]; exact N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
    exact h3.comp_continuousWithinAt (f := fun w : ℂ => InverseOn q.chart (closure half) (pt (w - (x₀:ℂ)))) (h2 _ ⟨z, hz, rfl⟩)
  · have h1 : pt (pkw q ρ x₀ z - (x₀:ℂ)) = q.chart (pt (z + (ρ:ℂ))) := by
      rw [show pkw q ρ x₀ z - (x₀:ℂ) = value (q.chart (pt (z + (ρ:ℂ)))) from add_sub_cancel_right _ _]
      exact N4_5.pt_value' (pkt_fin hS hcs hcp (by
        have h : 0 ≤ z.im := hz
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h))
    show value (InverseOn q.chart (closure half) (pt (pkw q ρ x₀ z - (x₀:ℂ)))) - (ρ:ℂ) = z
    rw [h1, N6_6Branch.inverse_at hS.pock (shift_bar hz ρ)]
    exact add_sub_cancel_right _ _

/-- The turned field of the pocket is the field in this chart. -/
theorem frd_fld (hS : Sees r μ c q ρ) (x₀ θa θb : ℝ) (g : HField) :
    frd k q ρ ((θa - θb) * chi k) (mvf k x₀ θa g) = coordField hWin (pkw q ρ x₀) (qar q ρ) (chi k) (shift g (θb * chi k)) := by
  obtain ⟨g1, g2, g3, g4, -⟩ := frd_pull (k := k) (b := 0) (ρ := ρ) hS.pock g
  unfold frd
  rw [mvf_turn]
  have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := fun w : ℂ => w + ((x₀:ℝ):ℂ)) (g := fun _ => θb * chi k) (g' := fun _ => -chi k * 0) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) (fun w hw => (N27_3K4.add_mem x₀).2 hw) continuousOn_const (θb * chi k) (θb * chi k) (fun _ _ => by simp) g
  rw [sub_self, N25_2Pin.shift_zero] at h1
  unfold mvf
  rw [← h1]
  exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (chi k) (f := fun z => z + (x₀:ℂ)) (a := fun _ => 0) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h)
    (N5_2Fin.shift_mapsTo x₀) continuousOn_const g1 g2 g3 g4 (fun _ _ => rfl) (fun _ _ => zero_add _) _

/-- What the chart covers. -/
theorem pkt_cov (hS : Sees r μ c q ρ) (hcs : c.Simple) (hcp : c.run 1 = pole) (x₀ : ℝ) {w : ℂ} : w ∈ pkw q ρ x₀ '' H ↔ w - (x₀:ℂ) ∈ points q.dom := by
  have h0 : ∀ ζ : ℂ, 0 < ζ.im → (q.chart (pt ζ) = pt (value (q.chart (pt ζ)))) := fun ζ h => (N4_5.pt_value' (pkt_fin hS hcs hcp h.le)).symm
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : (0:ℝ) < (z + (ρ:ℂ)).im := N5_2Fin.shift_mapsTo ρ hz
    have h2 : q.chart (pt (z + (ρ:ℂ))) ∈ onSphere q.dom := N9_8.image_half hS.pock ▸ ⟨_, ⟨_, h1, rfl⟩, rfl⟩
    rw [show pkw q ρ x₀ z - (x₀:ℂ) = value (q.chart (pt (z + (ρ:ℂ)))) from add_sub_cancel_right _ _]
    obtain ⟨y, hy, e⟩ := h2
    rw [← e]; exact hy
  · intro h
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := (N9_8.image_half hS.pock).symm ▸ (show pt (w - (x₀:ℂ)) ∈ onSphere q.dom from ⟨_, h, rfl⟩)
    refine ⟨ζ - (ρ:ℂ), ?_, ?_⟩
    · have h1 : (0:ℝ) < ζ.im := hζ
      show (0:ℝ) < (ζ - (ρ:ℂ)).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h1
    · show value (q.chart (pt (ζ - (ρ:ℂ) + (ρ:ℂ)))) + (x₀:ℂ) = w
      rw [sub_add_cancel, e]
      exact sub_add_cancel w (x₀:ℂ)

/-- **A connected set off the first line which meets the pocket stays in it.** -/
theorem pkt_in (hS : Sees r μ c q ρ) (hcs : c.Simple) (hcp : c.run 1 = pole) (x₀ : ℝ) {M : Set ℂ} (hM : IsPreconnected M) (hH : M ⊆ H)
    (ha : ∀ w ∈ M, pt (w - (x₀:ℂ)) ∉ c.trace) (hn : (M ∩ pkw q ρ x₀ '' H).Nonempty) : M ⊆ pkw q ρ x₀ '' H := by
  obtain ⟨z, -, hz⟩ := hS.pock.2.2.2.1
  have hM' : IsPreconnected ((fun w => w - (x₀:ℂ)) '' M) := hM.image _ (by fun_prop)
  have hsub : (fun w => w - (x₀:ℂ)) '' M ⊆ H \ c.finiteTrace := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, ha w hw⟩
    have h1 : (0:ℝ) < w.im := hH hw
    show (0:ℝ) < (w - (x₀:ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h1
  obtain ⟨w₀, hw₀, h2⟩ := hn
  have h3 : w₀ - (x₀:ℂ) ∈ connectedComponentIn (H \ c.finiteTrace) z := hz ▸ (pkt_cov hS hcs hcp x₀).1 h2
  intro w hw
  refine (pkt_cov hS hcs hcp x₀).2 ?_
  rw [hz, connectedComponentIn_eq h3]
  exact hM'.subset_connectedComponentIn ⟨w₀, hw₀, rfl⟩ hsub ⟨w, hw, rfl⟩

/-- **The rim**: a point of the first line on the boundary of the pocket comes from the left of `-ρ`. -/
theorem pkt_rim (hS : Sees r μ c q ρ) (hcs : c.Simple) (hcp : c.run 1 = pole) (x₀ : ℝ) {w : ℂ} (hw : w ∈ H) (hcl : w ∈ closure (pkw q ρ x₀ '' H))
    (htr : pt (w - (x₀:ℂ)) ∈ c.trace) : ∃ ξ : ℝ, ξ < -ρ ∧ pkw q ρ x₀ ξ = w := by
  have hh : pt (w - (x₀:ℂ)) ∈ half := ⟨_, by
    have h1 : (0:ℝ) < w.im := hw
    show (0:ℝ) < (w - (x₀:ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h1, rfl⟩
  have h1 : pt (w - (x₀:ℂ)) ∈ closure (onSphere q.dom) := by
    have h2 : ContinuousAt (fun w : ℂ => pt (w - (x₀:ℂ))) w := (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ => w - (x₀:ℂ))).continuousAt
    refine h2.continuousWithinAt.mem_closure hcl ?_
    intro y hy; exact ⟨_, (pkt_cov hS hcs hcp x₀).1 hy, rfl⟩
  rw [← N6_6Branch.closed_image hS.pock] at h1
  obtain ⟨p, hp, e⟩ := h1
  obtain ⟨hr1, hr2⟩ := ends_real hS
  rcases N5_2Fin.closure_half_cases hp with rfl | ⟨ζ, hζ, rfl⟩
  · rw [N5_3Fin.chart_pole hS.pock] at e
    rw [← e] at hh; exact absurd hh (notMem_half hr2)
  have hoff := off_ray hS (x := pt (ζ - (ρ:ℂ))) (N4_5.pt_mem_closure_half (by simpa using hζ))
  have e2 : translate (ρ:ℂ) (pt (ζ - (ρ:ℂ))) = pt ζ := by show pt (ζ - (ρ:ℂ) + (ρ:ℂ)) = _; rw [sub_add_cancel]
  rw [e2, e] at hoff
  by_cases hf : pt (ζ - (ρ:ℂ)) ∈ N5_2Fin.flk .left ρ
  swap
  · exact absurd htr (hoff hf).2.1
  rcases hf with h3 | ⟨y, hy, h3⟩
  · exact absurd h3 (OnePoint.coe_ne_infty _)
  have h4 : ((y:ℝ):ℂ) = ζ - (ρ:ℂ) := OnePoint.coe_injective h3
  have hy' : y ≤ -ρ := by
    have : ρ ≤ -1 * y := hy
    linarith
  refine ⟨y, hy'.lt_of_ne fun h5 => ?_, ?_⟩
  · have h6 : ζ = 0 := by rw [eq_add_of_sub_eq h4.symm, h5]; push_cast; ring
    rw [h6, N5_3Fin.chart_zero hS.pock] at e
    rw [← e] at hh; exact notMem_half hr1 hh
  · show value (q.chart (pt ((y:ℂ) + (ρ:ℂ)))) + (x₀:ℂ) = w
    rw [h4, sub_add_cancel, e]
    exact sub_add_cancel w (x₀:ℂ)

end IGBlueprint.Lib.N72_4Fin.Mg
