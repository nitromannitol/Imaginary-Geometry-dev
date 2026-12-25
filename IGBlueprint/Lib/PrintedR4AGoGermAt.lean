import IGBlueprint.Lib.PrintedR4AGoFront
import IGBlueprint.Lib.PrintedR4AGoSheet
import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.N31_8FinArc
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N17_3FinCarry
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_3Rep

/-!
# Around one time the singular line runs along a regular line, with the same logarithm

A piece of the ordinary line read in a travel disk, placed by the launch, is a prefix of the front
of the regular line with the same logarithm at the start.  Hence the two agree as germs, and their
logarithms agree.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal ContDiff unitInterval

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

/-- The part of a simple ordinary line between two times is the arc between them. -/
theorem segment_after_segment {η : ℝ≥0 → ℂ} (hc : Continuous η) {s v : ℝ≥0} (hs : 0 < s)
    (hsv : s < v) (hi : InjOn η (Icc 0 v)) (X : Stage) (hX : X.η = η) :
    (X.segment v).after (X.segment s) =
      arc (fun m : ℝ => η m.toNNReal) (s : ℝ) v := by
  set P : ℝ → ℂ := fun m => η m.toNNReal with hP
  have hv : (0 : ℝ) < v := by exact_mod_cast hs.trans hsv
  have hPc : Continuous P := hc.comp continuous_real_toNNReal
  have hPi : InjOn P (Icc 0 (v : ℝ)) := by
    intro a ha b hb e
    have h1 : a.toNNReal ∈ Icc 0 v := ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ha.2⟩
    have h2 : b.toNNReal ∈ Icc 0 v := ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hb.2⟩
    have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hi h1 h2 e)
    simpa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ hb.1] using h3
  have hseg : ∀ t : ℝ≥0, X.segment t = arc P 0 (t : ℝ) := by
    intro t
    unfold Stage.segment arc
    rw [hX]
    refine congrArg Curve.ofFun (funext fun u => ?_)
    simp [hP, sub_zero, zero_add]
  have hPl : ∀ q ∈ Ioo (0 : ℝ) v, LocArc P q := by
    intro q hq
    refine ⟨min q (v - q), lt_min hq.1 (sub_pos.2 hq.2), hPc.continuousOn, hPi.mono ?_⟩
    refine Icc_subset_Icc ?_ ?_
    · have := min_le_left q ((v : ℝ) - q); linarith
    · have := min_le_right q ((v : ℝ) - q); linarith
  obtain ⟨E, hE⟩ := part_arc_scaled (P := P) hv hPc.continuousOn hPl
  set c := arc P 0 (v : ℝ) with hcdef
  have hsimple : c.Simple := N31_8Fin.simple_arc hv hPc.continuousOn hPi
  have hsv' : (s : ℝ) / v ≤ 1 := (div_le_one hv).2 (by exact_mod_cast hsv.le)
  set a : I := ⟨(s : ℝ) / v, ⟨div_nonneg s.2 hv.le, hsv'⟩⟩ with ha
  have hva : (v : ℝ) * (a : ℝ) = s := by rw [ha]; exact mul_div_cancel₀ _ hv.ne'
  have h0 : ((E 0 : I) : ℝ) = 0 := by
    rw [show (0 : I) = ⊥ from rfl, E.map_bot]; rfl
  have h1 : ((E 1 : I) : ℝ) = 1 := by
    rw [show (1 : I) = ⊤ from rfl, E.map_top]; rfl
  have e1 := hE 0 a a.2.1
  have e2 := hE a 1 a.2.2
  rw [h0, hva] at e1
  rw [h1, hva] at e2
  simp only [Icc.coe_zero, Icc.coe_one, mul_zero, mul_one] at e1 e2
  rw [hseg v, hseg s, ← hcdef, ← e1, N10_7Fin.after_part hsimple (E a).2, e2]

/-- **Germ and logarithm at one time.** -/
theorem germ_at {κ α β θ : ℝ} {p : ℕ → ℂ} {n : ℕ} {X : Stage}
    (hc : Continuous X.η) {T : ℝ≥0} (hi : InjOn X.η (Icc 0 T)) {r δ : ℝ≥0} (hδ : 0 < δ)
    (hδr : 2 * δ ≤ r) (hrT : r + δ ≤ T)
    {B : TravelDisk} {G : Set ℂ} (hBG : points B.inside ⊆ G)
    (hG : ∀ w ∈ G, 0 < w.im ∧ w ≠ p 0 ∧ w ∉ cutSet p n)
    {zz : ℂ} {s v : ℝ≥0} (hs : s ∈ Ioo (r - δ) (r - δ / 2)) (hv : v = r + δ)
    {d' : Curve} (hdf : d'.finish = pt (X.η s))
    {L : Curve} (hpre : (d'.join ((X.segment v).after (X.segment s))).Prefix L)
    (htr : (d'.join ((X.segment v).after (X.segment s))).trace ⊆ pt '' points B.inside)
    {a : OffRay} {V : Window} {c : ℂ} (hmax : a.maximal V c) (hc0 : exp c = zz - p 0)
    (hcl : c = (lineSheet p n).log (zz - p 0))
    {τ : ℝ} (hτ : 0 < τ) (hfront : (a.front τ).map (translate (p 0)) = L) :
    ∃ q > (0 : ℝ),
      Germ (fun m => exp ((lineSheet p n).log (X.η m.toNNReal - p 0))) a.pos r q ∧
        a.u q = (lineSheet p n).log (X.η r - p 0) := by
  set Y : ℝ → ℂ := fun m => X.η m.toNNReal with hY
  set P : ℝ → ℂ := fun q => a.pos q + p 0 with hPdef
  have hsr : s < r := lt_of_lt_of_le hs.2 tsub_le_self
  have hrv : r < v := by rw [hv]; exact lt_add_of_pos_right r hδ
  have hsv : s < v := hsr.trans hrv
  have hs0 : 0 < s := lt_of_le_of_lt zero_le hs.1
  have hvT : v ≤ T := hv ▸ hrT
  have hYc : Continuous Y := hc.comp continuous_real_toNNReal
  have hYi : InjOn Y (Icc 0 (T : ℝ)) := by
    intro x hx y hy e
    have h1 : x.toNNReal ∈ Icc 0 T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hx.2⟩
    have h2 : y.toNNReal ∈ Icc 0 T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hy.2⟩
    have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hi h1 h2 e)
    simpa [Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1] using h3
  have hsv' : (s : ℝ) < v := by exact_mod_cast hsv
  have hsT : Icc (s : ℝ) v ⊆ Icc 0 (T : ℝ) :=
    Icc_subset_Icc s.2 (by exact_mod_cast hvT)
  have hYl : ∀ q ∈ Ioo (s : ℝ) v, LocArc Y q := by
    intro q hq
    refine ⟨min (q - s) (v - q), lt_min (sub_pos.2 hq.1) (sub_pos.2 hq.2), hYc.continuousOn,
      hYi.mono (Subset.trans (Icc_subset_Icc ?_ ?_) hsT)⟩
    · have := min_le_left (q - s) ((v : ℝ) - q); linarith
    · have := min_le_right (q - s) ((v : ℝ) - q); linarith
  have hcur : (X.segment v).after (X.segment s) = arc Y (s : ℝ) v :=
    segment_after_segment hc hs0 hsv (hi.mono (Icc_subset_Icc le_rfl hvT)) X rfl
  rw [hcur] at hpre htr
  have hne : (arc Y (s : ℝ) v).Nontrivial := by
    show (arc Y (s : ℝ) v).trace.Nontrivial
    have htrace : (arc Y (s : ℝ) v).trace =
        (fun u : ℝ => pt (Y (s + (v - s) * u))) '' unitInterval :=
      N5_2.trace_ofFun (OnePoint.continuous_coe.comp
        (hYc.comp (by fun_prop))).continuousOn
    rw [htrace]
    refine ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun e => ?_⟩
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at e
    have h1 := hYi (hsT (left_mem_Icc.2 hsv'.le)) (hsT (right_mem_Icc.2 hsv'.le))
      (OnePoint.coe_injective e)
    exact hsv'.ne h1
  have hac : Continuous a.pos := continuous_exp.comp hmax.1
  have hPc : Continuous P := hac.add continuous_const
  have hPl : ∀ q ∈ Ioo (0 : ℝ) τ, LocArc P q := by
    intro q hq
    obtain ⟨d, hd, hcd, hid⟩ := locArc_of (hmax.2.2.2.1 q hq.1)
    exact ⟨d, hd, hcd.add continuousOn_const, fun x hx y hy e => hid hx hy (add_right_cancel e)⟩
  have hL : L = arc P 0 τ := by
    have hF : Continuous fun u : ℝ => pt (a.pos (0 + (τ - 0) * u)) :=
      OnePoint.continuous_coe.comp (hac.comp (by fun_prop))
    rw [← hfront]
    show (arc a.pos 0 τ).map (translate (p 0)) = _
    unfold arc
    rw [N5_2.map_ofFun hF.continuousOn (N5_2.continuous_translate _)]
    rfl
  rw [hL] at hpre
  have hstart : (arc Y (s : ℝ) v).start = pt (X.η s) := by
    have h1 : (arc Y (s : ℝ) v).start = pt (Y (s + (v - s) * 0)) :=
      N4_3Rep.start_ofFun (OnePoint.continuous_coe.comp (hYc.comp (by fun_prop))).continuousOn
    rw [h1]; simp [hY]
  obtain ⟨q₂, ς, hq₂, hς0, hςv, hfol, hmem⟩ :=
    fol_of_prefix (P := P) (Y := Y) hτ hsv' hPc.continuousOn hPl hYc.continuousOn hYl hne
      (hdf.trans hstart.symm) hpre
  have hsr' : (s : ℝ) < r := by exact_mod_cast hsr
  have hrv' : (r : ℝ) < v := by exact_mod_cast hrv
  have hsmem : (s : ℝ) ∈ Icc (s : ℝ) v := left_mem_Icc.2 hsv'.le
  have hrmem : (r : ℝ) ∈ Icc (s : ℝ) v := ⟨hsr'.le, hrv'.le⟩
  have hvmem : (v : ℝ) ∈ Icc (s : ℝ) v := right_mem_Icc.2 hsv'.le
  have hq0 : 0 < ς r := lt_of_le_of_lt hς0 (hfol.mono hsmem hrmem hsr')
  have hrq : ς r ≤ q₂ := hςv ▸ (hfol.mono.monotoneOn hrmem hvmem hrv'.le)
  -- the positions of the front up to `q₂` lie in the disk
  have hin : ∀ q ∈ Icc 0 q₂, P q ∈ points B.inside := by
    intro q hq
    obtain ⟨w, hw, e⟩ := htr (hmem q hq)
    exact OnePoint.coe_injective e ▸ hw
  have hgood : ∀ w ∈ G, (∀ k ≤ n, w - p 0 + p 0 - p k ≠ 0) := by
    intro w hw k hk
    rw [sub_add_cancel]
    exact ne_of_notMem_cutSet (hG w hw).2.2 hk
  set g : ℝ → ℂ := fun q => (lineSheet p n).log (a.pos q) with hg
  have hgc : ContinuousOn g (Icc 0 q₂) := by
    intro q hq
    have hw := hG _ (hBG (hin q hq))
    have h0 : a.pos q ≠ 0 := fun h => by
      have := (hmax.2.2.1 ⟨q, rfl⟩).2
      exact this h
    have h1 : ContinuousAt (fun y => (lineSheet p n).log y) (a.pos q) := by
      show ContinuousAt (fun y => (Real.log ‖y‖ : ℂ) + (lineArg p n (y + p 0) : ℂ) * Complex.I) (a.pos q)
      have h2 : ContinuousAt (lineArg p n) (a.pos q + p 0) :=
        (harmonicAt_lineArg hw.2.2).1.continuousAt
      refine (continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h0))).add
        ((continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const)
      exact ContinuousAt.comp (g := lineArg p n) h2
        (continuous_id.add continuous_const).continuousAt
    exact (h1.comp hac.continuousAt).continuousWithinAt
  have hge : ∀ q ∈ Icc 0 q₂, exp (g q) = a.pos q := by
    intro q hq
    refine exp_lineSheet fun k hk => ?_
    have h := ne_of_notMem_cutSet (hG _ (hBG (hin q hq))).2.2 hk
    simpa [hPdef] using h
  have hq₂0 : 0 ≤ q₂ := hq0.le.trans hrq
  have hu0 : a.u 0 = g 0 := by
    have h1 : a.u 0 = c := hmax.2.1 0 le_rfl
    have h2 : a.pos 0 = zz - p 0 := by
      show exp (a.u 0) = _
      rw [h1, hc0]
    rw [h1, hcl, hg]
    show _ = (lineSheet p n).log (a.pos 0)
    rw [h2]
  have hlog : ∀ q ∈ Icc 0 q₂, a.u q = g q :=
    eqOn_of_exp_eq hmax.1.continuousOn hgc (fun q hq => (hge q hq).symm) hu0
  have hPY : P (ς r) = X.η r := by
    rw [hfol.pos r hrmem, hY]
    simp
  refine ⟨ς r, hq0, ?_, ?_⟩
  · have hYe : ∀ m ∈ Icc (s : ℝ) v, exp ((lineSheet p n).log (Y m - p 0)) = Y m - p 0 := by
      intro m hm
      have hmq : ς m ∈ Icc 0 q₂ :=
        ⟨hς0.trans (hfol.mono.monotoneOn hsmem hm hm.1),
          hςv ▸ hfol.mono.monotoneOn hm hvmem hm.2⟩
      refine exp_lineSheet fun k hk => ?_
      have h := ne_of_notMem_cutSet (hG _ (hBG (hin _ hmq))).2.2 hk
      rw [hfol.pos m hm] at h
      simpa using h
    set ε : ℝ := min ((r : ℝ) - s) (v - r) with hε
    have hε0 : 0 < ε := lt_min (sub_pos.2 hsr') (sub_pos.2 hrv')
    have hsub : Icc ((r : ℝ) - ε) (r + ε) ⊆ Icc (s : ℝ) v := by
      refine Icc_subset_Icc ?_ ?_
      · have := min_le_left ((r : ℝ) - s) ((v : ℝ) - r); linarith
      · have := min_le_right ((r : ℝ) - s) ((v : ℝ) - r); linarith
    refine ⟨ε, hε0, ς, rfl, ⟨hfol.cont.mono hsub, hfol.mono.mono hsub, fun m hm => ?_⟩⟩
    show a.pos (ς m) = exp ((lineSheet p n).log (X.η m.toNNReal - p 0))
    have h1 : P (ς m) = Y m := hfol.pos m (hsub hm)
    rw [hPdef] at h1
    rw [show X.η m.toNNReal = Y m from rfl, hYe m (hsub hm), ← h1, add_sub_cancel_right]
  · rw [hlog _ ⟨hq0.le, hrq⟩, hg]
    show (lineSheet p n).log (a.pos (ς r)) = _
    rw [← hPY, hPdef, add_sub_cancel_right]

end IGBlueprint.PrintedIV.R4A
