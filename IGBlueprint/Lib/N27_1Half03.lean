import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_BaseEscape
import IGBlueprint.Lib.N27_1_BothGrounded
import IGBlueprint.Lib.N27_1_ResidualGreen
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Law

/-! Pieces 4.03, 4.04, 4.10 and 4.11 of the first half of node 27.1. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6

theorem typicalKernel {k d : ℝ} {e : Side} {i : ℕ} {s : ℚ}
    {Q : Kernel Rec WallSample} (hQ : Given (wallLaw k e) (wallCut i s) id Q)
    (h : ∀ᵐ x ∂wallLaw k e, typical k e d x) :
    ∀ᵐ r ∂(wallLaw k e).map (wallCut i s), ∀ᵐ x ∂Q r, typical k e d x := by
  obtain ⟨hF, -, hK, -, heq⟩ := hQ
  set P := wallLaw k e with hP
  set N := toMeasurable P {x | ¬ typical k e d x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have h1 := heq univ N MeasurableSet.univ hNm
  have h2 : P {ω | wallCut i s ω ∈ (univ : Set Rec) ∧ id ω ∈ N} = 0 :=
    measure_mono_null (fun ω hω => hω.2) hN0
  rw [h2, preimage_univ, setLIntegral_univ] at h1
  have hKN : AEMeasurable (fun r => Q r N) (P.map (wallCut i s)) :=
    (Measure.measurable_coe hNm).comp_aemeasurable hK
  have h3 : ∫⁻ r, Q r N ∂P.map (wallCut i s) = 0 := by
    rw [lintegral_map' hKN hF]
    exact h1.symm
  filter_upwards [(lintegral_eq_zero_iff' hKN).1 h3] with r hr
  have hr' : ∀ᵐ x ∂Q r, x ∉ N := by
    rw [ae_iff]
    simpa using hr
  exact hr'.mono fun x hx => by_contra fun hc => hx (subset_toMeasurable _ _ hc)

variable {k d y : ℝ} {e : Side} {i : ℕ} {s : ℚ} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {obs : Window} {I J : Set ℝ}
    {μ : Measure WallSample} {L : Measure (WallSample × HField)}

theorem groundedSlice (hk : flowing k) (hr : ReadyAt i s k e r y f a)
    (hg : wallGround k e r (μ.map Prod.snd)) :
    let V := cutResidual WallU r
    Greenian V ∧ points V = points WallU \ r.2.trace r.1 ∧
    ∃ M : Fld WallU, ∃ m : ℂ → ℝ,
      r.2.grounded (Seed.flow k 0 0) (fun _ => e.sign * lam k) r.1 M ∧
      Harmonic (points V) m ∧ Represents M (points V) m ∧
      (μ.map Prod.snd).map (restrictField V) = gffLaw V m := by
  intro V
  obtain ⟨M, hM, hV, hlaw⟩ := hg
  obtain ⟨hr1, -, hK, hsub, c, j, q, d', U, F, S, -, -, -, hpb, -⟩ := hr
  obtain ⟨-, hdf, hinj, hmaps, -, -, h0, hy, hu, hv, -⟩ := hpb
  have hbank : bankWindow r.2 s = V := by
    show cutResidual WallU ((s:ℝ), r.2) = cutResidual WallU r
    rw [← hr1]
  rw [hbank] at hmaps h0 hy
  have hG := ResidualGreen hV hmaps
  have hW := properData_aroundI (e.sign * lam k)
  have hKU : r.2.trace r.1 ⊆ points WallU := by
    rw [hr1]
    intro z hz
    rw [mem_aroundI]
    have h1 := mem_closedBall_zero_iff.1 (hsub hz)
    have h2 := Complex.abs_im_le_norm z
    have h3 := (abs_le.1 (h2.trans h1)).1
    linarith
  have hKr : IsCompact (r.2.trace r.1) := by rw [hr1]; exact hK
  have huK : r.2.η s ∈ r.2.trace r.1 := by
    rw [hr1]
    exact Set.mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have hvU : -Complex.I ∉ points WallU := by
    rw [mem_aroundI]
    simp
  obtain ⟨g, hgh, hgr, -, -⟩ := BothGrounded (A := V) (b := r.2) (s := r.1)
    (p := Seed.flow k 0 0) (m := fun _ => e.sign * lam k) hW.1 hW.2.2.2.2 hV hKr hKU hM
    hdf hinj hmaps h0 hy huK hvU hu hv
  exact ⟨hG.2, hV, M, g, hM, hgh, hgr, hlaw g hgh hgr⟩

theorem landingStarts (hk : flowing k) (hw : Choice k d e r y f a m obs I J)
    (hs : Slice k e d i s r μ) (hj : Joint k e r y f a obs μ L)
    (hg : ∀ᵐ H ∂(wallWordA k e y).field k,
          let c := graphPath k (wallWordA k e y) H
          c.start = pt 0 ∧ c.trace ⊆ closure half ∧
          (c.start ≠ c.finish ∨ ¬ c.trace.Subsingleton → InjOn c.run (Ioo 0 1))) :
    ∀ᵐ z ∂L, typical k e d z.1 ∧
      ∀ t x', Landing obs J (graphPath k (wallWordA k e y) z.2) t x' →
        Starts k i s r z.1.1 (graphPath k (wallWordA k e y) z.2) t := by
  have h1 : ∀ᵐ z ∂L, typical k e d z.1 ∧ supported i s r z.1.1 := by
    refine ae_of_ae_map (p := fun x : WallSample => typical k e d x ∧ supported i s r x.1)
      measurable_fst.aemeasurable ?_
    rw [hj.fst]
    exact hs.good
  have h2 := ae_of_ae_map measurable_snd.aemeasurable (hj.snd.1.ae_le hg)
  filter_upwards [h1, h2] with z hz hc
  set c := graphPath k (wallWordA k e y) z.2 with hcdef
  refine ⟨hz.1, fun t x' hl => ?_⟩
  obtain ⟨ht, hx', hrun, himg⟩ := hl
  obtain ⟨hcon, hadm, hreg, -⟩ := hz.1
  obtain ⟨hc0, hctr, hinj⟩ := hc
  have hsubH : points obs ⊆ IGBlueprint.H := hw.window.2.2.1
  have hHalf : pt '' points obs ⊆ half := image_mono hsubH
  have hx0 : x' ≠ 0 := by
    obtain ⟨ρ, hρ, -, hdis⟩ := hw.launch
    rintro rfl
    exact hdis.le_bot ⟨⟨by linarith, hρ⟩, hx'⟩
  have hrun0 : c.run 0 = pt 0 := hc0
  have hint (u : ℝ) (hu : u ∈ Ioo 0 t) : c.run u ∈ pt '' IGBlueprint.H :=
    hHalf (himg (mem_image_of_mem _ hu))
  have hne0 (u : ℝ) (hu : u ∈ Ioo 0 t) (x0 : ℝ) : c.run u ≠ pt (x0:ℂ) := by
    intro h
    obtain ⟨z0, hz0, hz0e⟩ := hint u hu
    rw [h] at hz0e
    have h1 := OnePoint.coe_injective hz0e
    change (0:ℝ) < z0.im at hz0
    rw [h1] at hz0
    simp at hz0
  have hends : c.run 0 ≠ c.run t := by
    rw [hrun0, hrun]
    intro h
    have h1 := OnePoint.coe_injective h
    exact hx0 (by exact_mod_cast h1.symm)
  have hns : ¬ c.trace.Subsingleton := fun h =>
    hends (h (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
      (mem_image_of_mem _ ⟨ht.1.le, ht.2⟩))
  have hIoo := hinj (Or.inr hns)
  have hclass (u : ℝ) (hu : u ∈ Icc 0 t) : u = 0 ∨ u = t ∨ u ∈ Ioo 0 t := by
    rcases hu.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hu.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hInj : InjOn c.run (Icc 0 t) := by
    intro u hu v hv huv
    rcases hclass u hu with h | h | h <;> rcases hclass v hv with h' | h' | h'
    · rw [h, h']
    · rw [h, h'] at huv; exact absurd huv hends
    · rw [h, hrun0] at huv; exact absurd huv.symm (by simpa using hne0 v h' 0)
    · rw [h, h'] at huv; exact absurd huv.symm hends
    · rw [h, h']
    · rw [h, hrun] at huv; exact absurd huv.symm (hne0 v h' x')
    · rw [h', hrun0] at huv; exact absurd huv (by simpa using hne0 u h 0)
    · rw [h', hrun] at huv; exact absurd huv (hne0 u h x')
    · exact hIoo ⟨h.1, h.2.trans_le ht.2⟩ ⟨h'.1, h'.2.trans_le ht.2⟩ huv
  exact ⟨fun j => (hadm j).2, hcon, hreg, hz.2, hc0, hctr, hInj,
    fun u hu => hHalf (himg (mem_image_of_mem _ hu)), Lib.PlaneTurn.flow_good hk⟩

theorem simultaneous {p : Set Cap} (hp : p.Countable)
    (hg : ∀ b ∈ p, ∀ᵐ z ∂L, b.reads k i s z.1 (graphPath k (wallWordA k e y) z.2)) :
    ∀ᵐ z ∂L, ∀ b ∈ p, b.reads k i s z.1 (graphPath k (wallWordA k e y) z.2) :=
  (ae_ball_iff hp).2 hg

end IGBlueprint.Lib.N27_1.Q025.Half
