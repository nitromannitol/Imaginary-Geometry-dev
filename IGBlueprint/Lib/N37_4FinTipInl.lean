import IGBlueprint.Lib.N37_4FinTipSpl
import IGBlueprint.Lib.N37_4FinTipAcv
import IGBlueprint.Lib.N28_2P2cLaunch

/-!
# Node 37.4: charts of a nest, and the reading function of the chord without forces

`cap_inlay`: a chart which is flat over the outer cap of a nest is an inlay of the nest.
`rdr`: the reading function of the chord without forces in a nest.
`inlay_good`: the path of a chord, seen in an inlay whose base has no forces, is read by `rdr` from the field in this inlay, and this field is flat at
the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap CapChart hat hat_up Clear S0 zero_mem_S0 closure_kcap kcap_region)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)

/-- **A chart which is flat over the outer cap is an inlay.** -/
theorem cap_inlay {G k : ℂ → ℂ} {δ : ℝ} (hG : CapChart G δ k) {N : Nest} (hN : N.valid) (h : closure (points N.outer.inside) ⊆ S0 δ) :
    ∃ β, Inlay N (G '' H) (G Complex.I) (hat G k) β := by
  have hδ := hG.pos
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hd : ∀ u ∈ S0 δ, AnalyticAt ℂ (hat G k) u := fun u hu => hG.analyticAt hu
  have hne : ∀ u ∈ S0 δ, deriv (hat G k) u ≠ 0 := fun u hu => by
    rcases hu with h1 | h1
    · have h2 : hat G k =ᶠ[𝓝 u] G := eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds h1) fun w hw => hat_up hw
      rw [h2.deriv_eq]
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hG.diff hG.inj h1
    · have h2 : hat G k =ᶠ[𝓝 u] k := eventuallyEq_of_mem (isOpen_ball.mem_nhds h1) fun w hw => hG.hat_ball hw
      rw [h2.deriv_eq]
      have hd := hG.flat.diff
      have hi := hG.flat.inj
      rw [N27_1Fin.ball_zero_cast] at hd hi
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h1
  obtain ⟨a, ha, hda⟩ := hG.hat_deriv (x := 0) ⟨by linarith, hδ⟩
  rw [Complex.ofReal_zero] at hda
  obtain ⟨ℓ, c1, c2, c3⟩ := N27_1Fin.log_S0 (g := deriv (hat G k)) hδ
    (fun u hu => (hd u hu).deriv.differentiableAt.differentiableWithinAt) hne (c := (Real.log a : ℂ))
    (by rw [hda.deriv, ← Complex.ofReal_exp, Real.exp_log ha])
  have hfl : ∀ x ∈ N.outer.flat, (x : ℂ) ∈ S0 δ := fun x hx => h (N28_2P2.flat_mem_closure hN.2.2.1 hx)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ S0 δ → x ∈ Ioo (-δ) δ := fun x hx => by
    rcases hx with h1 | h1
    · have h2 : (0 : ℝ) < ((x : ℝ) : ℂ).im := h1
      simp at h2
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h1
      exact abs_lt.1 h1
  have him : ∀ z ∈ closure (points N.outer.inside), 0 ≤ z.im := fun z hz =>
    closure_minimal (fun w hw => (show (0 : ℝ) < w.im from N4_1.inside_le_hWin hN.2.2.1 hw).le) (isClosed_le continuous_const Complex.continuous_im) hz
  have hHo : IsOpen (G '' H) := QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hG.diff hG.inj QuantumZipper.isOpen_H subset_rfl
  refine ⟨fun z => (ℓ z).im, ?_, ?_, ?_, ?_, ?_, ?_, hG.hat_zero, ⟨?_, ?_⟩, ?_⟩
  · exact hG.diff.congr fun z hz => hat_up hz
  · have h1 : connectedComponentIn (G '' H) (G Complex.I) = G '' H :=
      ((N27_1Fin.convex_H.isPreconnected.image G hG.diff.continuousOn).connectedComponentIn (mem_image_of_mem G hI))
    rw [h1]
    exact (hG.inj.bijOn_image).congr fun z hz => (hat_up hz).symm
  · exact hat_up hI
  · exact fun z hz => (hd z (h hz)).continuousAt.continuousWithinAt
  · exact hG.injS0.mono h
  · intro x hx
    rw [hG.hat_real (hreal x (hfl x hx)), Complex.ofReal_im]
  · exact Complex.continuous_im.comp_continuousOn (c1.continuousOn.mono fun z hz => Or.inl hz)
  · exact fun z hz => N27_1Fin.argOf_im (c2 z (Or.inl hz))
  · intro x hx
    have hx' := hfl x ⟨hx.1.le, hx.2.le⟩
    have h1 : ContinuousAt (fun z => (ℓ z).im) (x : ℂ) := Complex.continuous_im.continuousAt.comp (N27_1Fin.contAt_S0 c1 hx')
    have h2 : (ℓ x).im = 0 := N27_3Fin.im3_zero hG c1 c2 (by rw [c3, Complex.ofReal_im]) (hreal x hx')
    have h3 := h1.tendsto
    simp only [h2] at h3
    exact h3.mono_left nhdsWithin_le_nhds

/-- **The reading function of the chord without forces.** -/
def rdr (q : ℝ) (N : Nest) : Fld N.middle.inside → Curve := Classical.epsilon fun G => atOpening N q .bare G

theorem ready_bare : Word.bare.ready := N5_2.ready_of_legal legal_bare

theorem rdr_spec {q : ℝ} (hq : flowing q) {N : Nest} (hN : N.valid) : atOpening N q .bare (rdr q N) :=
  Classical.epsilon_spec (N37_3.exists_atOpening hq.1 ready_bare hN)

/-- An inlay whose base is off the forces matches the identity. -/
theorem inlay_matches {N : Nest} {V : Set ℂ} {c : ℂ} {B : ℂ → ℂ} {β : ℂ → ℝ} (h : Inlay N V c B β) (hN : N.valid) {w : Word} {r : ℝ}
    (hw : Clear w r) (hr : ∀ x ∈ N.outer.flat, |(B x).re| < r) (q : ℝ) :
    (N37_3.idLaunch .bare).matchesOn N q (launchOf w B β) := by
  intro x hx
  have h0 : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hx' : x ∈ N.outer.flat := ⟨hx.1.le, hx.2.le⟩
  have hB0 : (B ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h.zero, Complex.zero_re]
  have hneg : x < 0 ↔ (B x).re < 0 := by
    have := (h.mono hN).lt_iff_lt hx' h0
    simp only [hB0] at this
    exact this.symm
  have hz : x = 0 ↔ (B x).re = 0 := by
    have := (h.mono hN).injOn.eq_iff hx' h0
    simp only [hB0] at this
    exact this.symm
  have hb : Clear Word.bare (|x| + 1) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨?_, ⟨0, tendsto_const_nhds, h.flat x hx⟩, fun _ => ?_⟩
  · show x ∈ Word.bare.marks ↔ (B x).re ∈ w.marks
    rw [hb.marks (by linarith), hw.marks (hr x hx'), hz]
  · show Word.bare.heights q x = w.heights q (B x).re
    rw [hb.heights q (by linarith), hw.heights q (hr x hx')]
    simp only [hneg]

/-- **The chord in an inlay is read by the reading function**, and its field is flat at the boundary. -/
theorem inlay_good {q : ℝ} (hq : flowing q) {N : Nest} {V : Set ℂ} {c : ℂ} {B : ℂ → ℂ} {β : ℂ → ℝ} (h : Inlay N V c B β) (hN : N.valid)
    (hV : V ⊆ H) {w : Word} (hwr : w.ready) {r : ℝ} (hw : Clear w r) (hr : ∀ x ∈ N.outer.flat, |(B x).re| < r) :
    ∀ᵐ u ∂paired q w, rdr q N ((launchOf w B β).localField N q u.2) = (launchOf w B β).segment N u.1 ∧
      (launchOf w B β).localField N q u.2 ∈ Vn q N.middle.inside := by
  have hA := N37_3.idLaunch_valid hN ready_bare
  have hB := h.valid hN hV hwr
  have hE := ((N4_1Final.n4_1 q hq.1).1 N _ _ hN hA hB (inlay_matches h hN hw hr q)).1
  obtain ⟨hGm, hG⟩ := rdr_spec hq hN
  have mA := N4_1.experiment_aemeasurable hN hA hq.1
  have mB := N4_1.experiment_aemeasurable hN hB hq.1
  have hgeo := N37_3.ae_paired_geom hq.1 N1_3.ordered_bare
  have h1 : ∀ᵐ u ∂(N37_3.idLaunch .bare).experiment N q, rdr q N u.2 = u.1 ∧ u.2 ∈ Vn q N.middle.inside := by
    refine (ae_map_iff mA ((measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst).inter (measurable_snd (measurableSet_vn q _)))).2 ?_
    filter_upwards [hG, vn_ae hq.1 (N4_1.inside_le_hWin hN.2.1), hgeo] with u h1 h2 h3
    rw [N37_3.localField_id hN]
    refine ⟨?_, h2⟩
    show rdr q N (restrictField N.middle.inside u.2) = Launch.segment N (N37_3.idLaunch Word.bare) u.1
    rw [h1, N37_3.segment_id hN _ h3.1 h3.2]
  exact ae_of_ae_map mB (hE.2.ae_le h1)

end IGBlueprint.Lib.N37_4Fin
