import IGBlueprint.S72ConeData
import IGBlueprint.Lib.N6_4Reflect
import IGBlueprint.Lib.N67_2FinSep
import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N15_1Gaps

/-!
# Node 72.9, `ArcStep`: the direction of a bank along the real axis

`rp s u`: the real point of the side `s` with distance `u` from the source. `dir`: where the bank of the other side runs along the axis without
the bank of the side `s`, it runs towards the source. The chart of a disk between the banks is real there, so it increases.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinArc
open IGBlueprint IGBlueprint.Lib

/-- The real point of the side `s` with distance `u` from the source. -/
def rp (s : Side) (u : ℝ) : Sph := realPt (s.sign * u)

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

theorem rp_cont (s : Side) : Continuous (rp s) :=
  OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

theorem rp_inj (s : Side) : Function.Injective (rp s) := fun a b h => by
  have h1 : ((s.sign * a : ℝ) : ℂ) = ((s.sign * b : ℝ) : ℂ) := OnePoint.coe_injective h
  exact mul_left_cancel₀ (sign_ne s) (by exact_mod_cast h1)

theorem rp_ne_pole (s : Side) (u : ℝ) : rp s u ≠ pole := OnePoint.coe_ne_infty _

theorem rp_ne_zero (s : Side) {u : ℝ} (h : 0 < u) : rp s u ≠ pt 0 := fun e => by
  have h1 : rp s u = rp s 0 := by rw [e]; unfold rp realPt; simp
  exact h.ne' (rp_inj s h1)

theorem rp_not_half (s : Side) (u : ℝ) : rp s u ∉ half := fun h => by
  have := N57_2Fin.pt_half.1 (show pt ((s.sign * u : ℝ) : ℂ) ∈ half from h)
  rw [Complex.ofReal_im] at this; exact lt_irrefl _ this

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-- The times of the points of a simple curve. -/
theorem time_inj {c : Curve} {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) (h : c.firstTime {x} = c.firstTime {y}) : x = y := by
  rw [← (N17_2Step.firstTime_spec hx).2, h, (N17_2Step.firstTime_spec hy).2]

theorem closed_seg {c : Curve} {s : Side} {a b : ℝ} (hab : a < b) (h : ∀ u ∈ Ioo a b, rp s u ∈ c.trace) : ∀ u ∈ Icc a b, rp s u ∈ c.trace := by
  have h1 : closure (Ioo a b) ⊆ rp s ⁻¹' c.trace := closure_minimal h ((trace_closed c).preimage (rp_cont s))
  rwa [closure_Ioo hab.ne] at h1

/-- **The bank of the other side runs towards the source.** -/
theorem dir {Z : BankPair} {X : Curve} (h : Z.ordered X) (hh : ∀ C ∈ Z.disks, C.U ⊆ half) (s : Side) {a b : ℝ} (hab : a < b)
    (hB : ∀ u ∈ Ioo a b, rp s u ∈ (Z s.opp).trace ∧ rp s u ∉ (Z s).trace) :
    StrictAntiOn (fun u => (Z s.opp).firstTime {rp s u}) (Icc a b) := by
  set B := Z s.opp with hBd
  have hBs : B.Simple := (h.1 s.opp).1
  have hin := closed_seg hab fun u hu => (hB u hu).1
  have hTc : ContinuousOn (fun u => B.firstTime {rp s u}) (Icc a b) := (N67_2Fin.time_cont hBs).comp (rp_cont s).continuousOn hin
  have hTi : InjOn (fun u => B.firstTime {rp s u}) (Icc a b) := fun u hu w hw e => rp_inj s (time_inj (hin u hu) (hin w hw) e)
  refine (hTc.strictMonoOn_of_injOn_Icc' hab.le hTi).resolve_left fun hm => ?_
  -- the disk at the middle point
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hnc : rp s ((a + b) / 2) ∈ B.trace \ Z.contacts := ⟨(hB _ hmid).1, fun hc => (hB _ hmid).2 (by cases s; exacts [hc.1, hc.2])⟩
  obtain ⟨C, ⟨hC, hCo⟩, -⟩ := h.2.2.2.1 s.opp _ hnc
  have hCh := hh C hC
  obtain ⟨-, hl, hpre, f, hf⟩ := hC
  obtain ⟨⟨⟨⟨⟨-, hU, hb, -, hdf⟩, hc⟩, h0, h1⟩, hi⟩, hs⟩ := hf
  have hle := (hpre s.opp).1
  have hen := (hpre s.opp).2.1
  have hα := N17_2Step.firstTime_spec hle
  have hβ := N17_2Step.firstTime_spec hen
  have hlt : B.firstTime {C.leave} < B.firstTime {C.enter} := (hpre s.opp).2.2.lt_of_ne fun e => by
    have h2 := time_inj hle hen e
    rw [← h0, ← h1] at h2
    have h3 : pt 0 ∈ closure half := by simpa [realPt] using N9_8.realPt_mem_closure_half 0
    exact OnePoint.coe_ne_infty _ (hi h3 N4_5.pole_mem_closure_half h2)
  have hop : (Z.across C s.opp).openTrace = B.run '' Ioo (B.firstTime {C.leave}) (B.firstTime {C.enter}) :=
    N15_1.openTrace_part' hBs hα.1.1 hlt hβ.1.2
  have hbk := (hs s.opp).trans hop
  -- the parameter of the chart along the bank
  have hpos : ∀ y > 0, ∃ r ∈ Ioo (B.firstTime {C.leave}) (B.firstTime {C.enter}), B.run r = f (rp s.opp y) := fun y hy =>
    hbk.subset ⟨_, ⟨s.opp.sign * y, by cases s <;> simpa [Side.ray, Side.opp, Side.sign] using hy, rfl⟩, rfl⟩
  have hff : ∀ r ∈ Ioo (B.firstTime {C.leave}) (B.firstTime {C.enter}), B.firstTime {B.run r} = r := fun r hr =>
    N15_1.firstTime_run hBs ⟨hα.1.1.trans hr.1.le, hr.2.le.trans hβ.1.2⟩
  have hz0 : rp s.opp 0 = pt 0 := by unfold rp realPt; simp
  have hθm : ∀ y ≥ 0, f (rp s.opp y) ∈ B.trace := fun y hy => by
    rcases hy.eq_or_lt with e | hy
    · rw [← e, hz0, h0]; exact hle
    · obtain ⟨r, hr, e⟩ := hpos y hy
      exact ⟨r, ⟨hα.1.1.trans hr.1.le, hr.2.le.trans hβ.1.2⟩, e⟩
  set θ : ℝ → ℝ := fun y => B.firstTime {f (rp s.opp y)} with hθ
  have hθc : ContinuousOn θ (Ici 0) := (N67_2Fin.time_cont hBs).comp
    (hc.comp (rp_cont s.opp).continuousOn fun y _ => N9_8.realPt_mem_closure_half _) hθm
  have hθi : InjOn θ (Ici 0) := fun y hy y' hy' e =>
    rp_inj s.opp (hi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) (time_inj (hθm y hy) (hθm y' hy') e))
  have hθs : StrictMonoOn θ (Ici 0) := fun y hy y' hy' hyy => by
    have hy0 : (0 : ℝ) < y' := lt_of_le_of_lt hy hyy
    have hsub : Icc 0 y' ⊆ Ici (0 : ℝ) := fun x hx => hx.1
    rcases (hθc.mono hsub).strictMonoOn_of_injOn_Icc' hy0.le (hθi.mono hsub) with h2 | h2
    · exact h2 ⟨hy, hyy.le⟩ ⟨hy0.le, le_rfl⟩ hyy
    · have h3 : θ y' < θ 0 := h2 ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0
      obtain ⟨r, hr, e⟩ := hpos y' hy0
      have h4 : θ y' = r := by simp only [hθ]; rw [← e]; exact hff r hr
      have h5 : θ 0 = B.firstTime {C.leave} := by simp only [hθ]; rw [hz0, h0]
      rw [h4, h5] at h3
      exact absurd h3 (not_lt.2 hr.1.le)
  -- near the middle point the chart is real
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, ex⟩ := (hs s.opp).symm.subset hCo
  have hy₀ : 0 < s.opp.sign * x₀ := hx₀
  have hsg : ∀ x : ℝ, rp s.opp (s.opp.sign * x) = realPt x := fun x => by
    unfold rp; congr 1; cases s <;> simp [Side.opp, Side.sign]
  have hT0 : θ (s.opp.sign * x₀) = B.firstTime {rp s ((a + b) / 2)} := by simp only [hθ]; rw [hsg, ex]
  have hnb : ∀ᶠ x in 𝓝 x₀, 0 < s.opp.sign * x ∧ θ (s.opp.sign * x) ∈ Ioo (B.firstTime {rp s a}) (B.firstTime {rp s b}) := by
    have hm' : Continuous fun x : ℝ => s.opp.sign * x := continuous_const.mul continuous_id
    have h2 : ContinuousAt (fun x => θ (s.opp.sign * x)) x₀ :=
      (hθc.continuousAt (Ici_mem_nhds hy₀)).comp (f := fun x : ℝ => s.opp.sign * x) hm'.continuousAt
    refine (hm'.continuousAt.eventually (lt_mem_nhds hy₀)).and (h2.eventually (Ioo_mem_nhds ?_ ?_))
    · show _ < θ (s.opp.sign * x₀); rw [hT0]; exact hm ⟨le_rfl, hab.le⟩ ⟨hmid.1.le, hmid.2.le⟩ hmid.1
    · show θ (s.opp.sign * x₀) < _; rw [hT0]; exact hm ⟨hmid.1.le, hmid.2.le⟩ ⟨hab.le, le_rfl⟩ hmid.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnb
  have hreal : ∀ x ∈ Metric.ball x₀ ε, ∃ w ∈ Icc a b, f (realPt x) = rp s w ∧ B.firstTime {rp s w} = θ (s.opp.sign * x) := fun x hx => by
    obtain ⟨h2, h3⟩ := hball x hx
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc hab.le hTc ⟨h3.1.le, h3.2.le⟩
    refine ⟨w, hw, ?_, e⟩
    have h4 := hθm _ h2.le
    rw [hsg] at h4
    refine (time_inj (hin w hw) h4 (e.trans ?_)).symm
    simp only [hθ]; rw [hsg]
  have hfin : ∀ z ∈ QuantumZipper.H ∪ Complex.ofReal '' Metric.ball x₀ ε, f (pt z) ≠ pole ∧ pt z ∈ closure half := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · have h2 : pt z ∈ half := ⟨z, hz, rfl⟩
      obtain ⟨w, -, e⟩ := hCh (hb.mapsTo h2)
      exact ⟨by rw [← e]; exact OnePoint.coe_ne_infty _, subset_closure h2⟩
    · obtain ⟨w, -, e, -⟩ := hreal x hx
      exact ⟨by show f (realPt x) ≠ pole; rw [e]; exact rp_ne_pole _ _, N9_8.realPt_mem_closure_half x⟩
  have hFc : ContinuousOn (localCoord f) (QuantumZipper.H ∪ Complex.ofReal '' Metric.ball x₀ ε) := fun z hz => by
    obtain ⟨h2, h3⟩ := hfin z hz
    have h4 : ContinuousWithinAt (fun z => f (pt z)) (QuantumZipper.H ∪ Complex.ofReal '' Metric.ball x₀ ε) z :=
      (hc _ h3).comp (f := pt) OnePoint.continuous_coe.continuousWithinAt fun y hy => (hfin y hy).2
    have h5 : ContinuousAt value (f (pt z)) := by
      rw [← N17_2Chart.pt_value h2]; exact N59_2Fin.continuousAt_value
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => f (pt z)) h5 h4
  have hval : ∀ z ∈ QuantumZipper.H, pt (localCoord f z) = f (pt z) := fun z hz => N17_2Chart.pt_value (hfin z (Or.inl hz)).1
  have hmon := N6_4.strictMonoOn_re Metric.isOpen_ball hFc
    (fun z hz => (hdf z ⟨z, hz, rfl⟩ (hfin z (Or.inl hz)).1).differentiableWithinAt)
    (fun x hx => by
      obtain ⟨w, -, e, -⟩ := hreal x hx
      show (value (f (realPt x))).im = 0
      rw [e]; exact Complex.ofReal_im _)
    (fun z hz => N57_2Fin.pt_half.1 (by rw [hval z hz]; exact hCh (hb.mapsTo ⟨z, hz, rfl⟩)))
    (fun z hz w hw e => OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((hval z hz).symm.trans ((congrArg pt e).trans (hval w hw)))))
    (convex_ball x₀ ε) Subset.rfl
  have hx1 : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self hε
  have hx2 : x₀ + ε / 2 ∈ Metric.ball x₀ ε := by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  obtain ⟨w1, hw1, e1, t1⟩ := hreal _ hx1
  obtain ⟨w2, hw2, e2, t2⟩ := hreal _ hx2
  have h6 : (value (f (realPt x₀))).re < (value (f (realPt (x₀ + ε / 2)))).re := hmon hx1 hx2 (by linarith)
  rw [e1, e2] at h6
  have h7 : s.sign * w1 < s.sign * w2 := by simpa [rp, realPt, value, pt] using h6
  have p1 := (hball _ hx1).1
  have p2 := (hball _ hx2).1
  cases s
  · have h8 : w2 < w1 := by simp only [Side.sign] at h7; linarith
    have h9 := hm hw2 hw1 h8
    simp only at h9
    rw [t1, t2] at h9
    exact absurd (hθs p1.le p2.le (by simp only [Side.opp, Side.sign]; linarith)) (not_lt.2 h9.le)
  · have h8 : w1 < w2 := by simp only [Side.sign] at h7; linarith
    have h9 := hm hw1 hw2 h8
    simp only at h9
    rw [t1, t2] at h9
    exact absurd (hθs p2.le p1.le (by simp only [Side.opp, Side.sign]; linarith)) (not_lt.2 h9.le)

end IGBlueprint.Lib.N72_9FinArc
