import MoT.S28K1G

/-!
# Piece 28.K1, proof, part 7: the lenses are pieces

`lens_piece`: the projected chart of a lens between two walls is a piece, the left bank on the upper wall and the right bank on the lower one,
with the time intervals of its cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below pk lineArc lineArc_mid)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin

variable {a c : Passage} {F : SphereMap} {l : Lens} {e i e' i' : ℝ → ℝ} {s₀ s₁ t₀ t₁ : ℝ} {f : ℝ → ℂ}

/-- An increasing clock runs through the interval between its limits. -/
theorem clock_image {g : ℝ → ℝ} {α β : ℝ} (hc : ContinuousOn g (Ioi 0)) (hm : StrictMonoOn g (Ioi 0))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 α)) (h1 : Tendsto g atTop (𝓝 β)) : g '' Ioi 0 = Ioo α β := by
  refine Subset.antisymm ?_ (isPreconnected_Ioi.intermediate_value_Ioo (l₁ := 𝓝[>] 0) (l₂ := atTop) (by
    exact inf_le_right) (le_principal_iff.2 (Ioi_mem_atTop 0)) hc h0 h1)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (0:ℝ) < x := hx
  constructor
  · have h2 : α ≤ g (x / 2) := le_of_tendsto h0 (by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx')] with t ht using (hm ht.1 (half_pos hx') ht.2).le)
    exact h2.trans_lt (hm (half_pos hx') hx (half_lt_self hx'))
  · have h2 : g (x + 1) ≤ β := ge_of_tendsto h1 (by
      filter_upwards [Ioi_mem_atTop (x + 1)] with t ht using (hm (show (0:ℝ) < x + 1 by linarith) (show (0:ℝ) < t by linarith [mem_Ioi.1 ht]) ht).le)
    exact (hm hx (show (0:ℝ) < x + 1 by linarith) (by linarith)).trans_le h2

/-- The compactified time of a wall along a ray of a chart. -/
theorem ray_image (hf : ProperLine f) {G : SphereMap} (hG : ContinuousOn G (closure half)) {s : Side} {w : ℝ → ℝ}
    (hc : ContinuousOn w (Ioi 0)) (hm : StrictMonoOn w (Ioi 0)) (h : ∀ x > 0, G (realPt (s.sign * x)) = pt (pk (f (w x)))) {p q : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (h0 : G (pt 0) = pt (lineArc f p)) (h1 : G pole = pt (lineArc f q)) :
    (fun x => Real.sigmoid (w x)) '' Ioi 0 = Ioo p q := by
  have hsg : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have hinv := cont_inv isCompact_Icc (N77_2Fin.arc_cont hf) (OnePoint.coe_injective.comp_injOn (N29_5Fin.lineArc_injOn hf))
  have hinj := (OnePoint.coe_injective (X := ℂ)).comp_injOn (N29_5Fin.lineArc_injOn hf)
  have key : ∀ (φ : Filter ℝ) (P : Sph) (r : ℝ), r ∈ Icc (0:ℝ) 1 → P ∈ closure half → G P = pt (lineArc f r) → (∀ᶠ x in φ, 0 < x) →
      Tendsto (fun x : ℝ => realPt (s.sign * x)) φ (𝓝 P) → Tendsto (fun x => Real.sigmoid (w x)) φ (𝓝 r) := by
    intro φ P r hr hP hPr hφ hl
    have hl' : Tendsto (fun x : ℝ => realPt (s.sign * x)) φ (𝓝[closure half] P) :=
      tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun x => N9_8.realPt_mem_closure_half _⟩
    have h2 : Tendsto (fun x : ℝ => G (realPt (s.sign * x))) φ (𝓝 (pt (lineArc f r))) := hPr ▸ (hG P hP).tendsto.comp hl'
    have hmem : ∀ᶠ x in φ, G (realPt (s.sign * x)) = pt (lineArc f (Real.sigmoid (w x))) := by
      filter_upwards [hφ] with x hx
      rw [h x hx, arc_sig]
    have h3 : Tendsto (fun x : ℝ => G (realPt (s.sign * x))) φ (𝓝[(fun t => pt (lineArc f t)) '' Icc 0 1] (pt (lineArc f r))) :=
      tendsto_nhdsWithin_iff.2 ⟨h2, by
        filter_upwards [hmem] with x hx
        rw [hx]; exact ⟨_, Ioo_subset_Icc_self (sig_mem _), rfl⟩⟩
    have h4 := (hinv _ ⟨r, hr, rfl⟩).tendsto.comp h3
    have e1 : invFunOn (fun t => pt (lineArc f t)) (Icc 0 1) (pt (lineArc f r)) = r := hinj.leftInvOn_invFunOn hr
    rw [e1] at h4
    refine h4.congr' ?_
    filter_upwards [hmem] with x hx
    show invFunOn (fun t => pt (lineArc f t)) (Icc 0 1) (G (realPt (s.sign * x))) = _
    rw [hx]; exact hinj.leftInvOn_invFunOn (Ioo_subset_Icc_self (sig_mem _))
  refine clock_image (continuous_sigmoid.comp_continuousOn hc) (Real.sigmoid_strictMono.comp_strictMonoOn hm) ?_ ?_
  · refine key _ (pt 0) p hp (N4_5.pt_mem_closure_half (by simp)) h0 self_mem_nhdsWithin ?_
    have : Tendsto (fun x : ℝ => realPt (s.sign * x)) (𝓝 0) (𝓝 (realPt (s.sign * 0))) :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).tendsto 0
    rw [mul_zero] at this
    have e0 : realPt 0 = pt 0 := by simp [realPt]
    rw [← e0]; exact this.mono_left nhdsWithin_le_nhds
  · refine key _ pole q hq N4_5.pole_mem_closure_half h1 (Ioi_mem_atTop 0) ?_
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : Tendsto (fun x : ℝ => |s.sign| * |x|) atTop atTop := tendsto_abs_atTop_atTop.const_mul_atTop (abs_pos.2 hsg)
    refine this.congr fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]

/-- The left wall and the right wall of the sector. -/
def wal (a c : Passage) (s : Side) : Curve := s.select (pj c) (pj a)

/-- The chart of a lens, projected. -/
def prc (l : Lens) : SphereMap := expPacked ∘ l.chart

theorem prc_cont (hS : Str a c) (hi : l.incident a c) : ContinuousOn (prc l) (closure half) :=
  (N74_3Fin.exp_cont a c).comp hi.1.2.2.1 (N74_3Fin.one_maps hS hi)

theorem prc_mid (hl : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : prc l (pt z) = proj (l.liftMap z) := by
  show expPacked (l.chart (pt z)) = _
  have h1 := hl.chart z hz
  have hD : ∀ w : ℂ, |w.re| + |w.im| = 1 → pk (l.liftMap z) ≠ w := fun w hw e => by
    have := N29_5Fin.pk_mem (l.liftMap z)
    have h2 : |(pk (l.liftMap z)).re| + |(pk (l.liftMap z)).im| < 1 := this
    rw [e] at h2; linarith
  unfold expPacked
  have n0 : pt (pk (l.liftMap z)) ≠ pt (-1) := fun h => hD (-1) (by norm_num) (OnePoint.coe_injective h)
  have n1 : pt (pk (l.liftMap z)) ≠ pt 1 := fun h => hD 1 (by norm_num) (OnePoint.coe_injective h)
  rw [h1, ite_eq_right n0, ite_eq_right n1, N29_5Fin.unpack_pk]
  rfl

theorem prc_ext (hS : Sec a c) (hi : l.incident a c) : Extended (prc l) half (proj '' points l.dom) := by
  obtain ⟨hl, -⟩ := exists_walls hS.str.la hS.str.lc hi.1 hi.2.2
  have hsub : points l.dom ⊆ band1 a c := inc_sub hi
  have hinj : InjOn proj (points l.dom) := (hS.injGap.mono hS.sub1).mono hsub
  have hm : ∀ z ∈ H, prc l (pt z) = proj (l.liftMap z) := fun z hz => prc_mid hl (H_sub hz)
  have ho := isOpen_dom hi hS.str
  refine ⟨⟨hi.1.1.1, ⟨open_proj _ ho, ?_⟩, ⟨?_, ?_, ?_⟩, (prc_cont hS.str hi).mono subset_closure, fun z hz _ => ?_⟩, prc_cont hS.str hi⟩
  · obtain ⟨-, ⟨z, hz, h⟩, -⟩ := hi
    refine IsConnected.image ?_ _ cont_proj.continuousOn
    rw [h]; exact isConnected_connectedComponentIn_iff.2 hz
  · rintro _ ⟨z, hz, rfl⟩; rw [hm z hz]; exact ⟨_, hl.maps hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hm z hz, hm w hw] at h
    rw [hl.inj (H_sub hz) (H_sub hw) (hinj (hl.maps hz) (hl.maps hw) h)]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hl.surj hu
    exact ⟨pt z, half_mem hz, hm z hz⟩
  · obtain ⟨w, hw, e⟩ := hz
    have hz' : z ∈ H := OnePoint.coe_injective e ▸ hw
    have h1 : DifferentiableAt ℂ (fun z => Complex.exp (l.liftMap z)) z :=
      ((hl.diff z hz').differentiableAt (isOpen_H.mem_nhds hz')).cexp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_H.mem_nhds hz'] with x hx
    show value (prc l (pt x)) = _
    rw [hm x hx]; rfl

/-- The beginning and the end of the cell on the walls. -/
def cbeg (e e' : ℝ → ℝ) (s₀ t₀ : ℝ) (s : Side) : ℝ := s.select (e t₀) (e' s₀)

/-- **A lens is a piece.** -/
theorem lens_piece (hS : Sec a c) (hi : l.incident a c) (hc : Clk c e i) (ha : Clk a e' i') (hC : Cof a c l s₀ s₁ t₀ t₁) :
    ∃ u : Side → ℝ → ℝ, (∀ s, ChordChart (prc l) (proj '' points l.dom) ((wal a c s).run (cbeg e e' s₀ t₀ s)) ((wal a c s).run (cbeg e e' s₁ t₁ s)) ∧
      RunsAlong (prc l) s (wal a c s) (cbeg e e' s₀ t₀ s) (cbeg e e' s₁ t₁ s) (u s)) ∧
      ∀ x > 0, c.pos (N29_5Fin.lt (i (u .left x))) = l.liftMap ((-x : ℝ) : ℂ) ∧ a.pos (N29_5Fin.lt (i' (u .right x))) = l.liftMap x := by
  obtain ⟨hl, τ, σ, W⟩ := exists_walls hS.str.la hS.str.lc hi.1 hi.2.2
  have hE := prc_ext hS hi
  have p0 : ∀ x > (0:ℝ), ((-x : ℝ) : ℂ) ∈ closure H \ {0} := fun x hx => ⟨ofReal_clH _, by simpa using hx.ne'⟩
  have p1 : ∀ x > (0:ℝ), ((x : ℝ) : ℂ) ∈ closure H \ {0} := fun x hx => ⟨ofReal_clH _, by simpa using hx.ne'⟩
  have cc := hC.cell
  -- the clocks
  have mσ : StrictMonoOn (fun x => σ (-x)) (Ioi 0) := fun x hx y hy hxy =>
    W.la (show -y < 0 from neg_lt_zero.2 hy) (show -x < 0 from neg_lt_zero.2 hx) (neg_lt_neg hxy)
  have cσ : ContinuousOn (fun x => σ (-x)) (Ioi 0) := W.lc.comp continuous_neg.continuousOn fun x hx => mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 hx))
  have vL : ∀ x > 0, l.chart (realPt (Side.left.sign * x)) = pt (pk (c.pos (σ (-x)))) := fun x hx => by
    have e1 : Side.left.sign * x = -x := by simp [Side.sign]
    rw [e1]; show l.chart (pt _) = _
    rw [hl.chart _ (p0 x hx), W.left _ (neg_lt_zero.2 hx)]
  have vR : ∀ x > 0, l.chart (realPt (Side.right.sign * x)) = pt (pk (a.pos (τ x))) := fun x hx => by
    have e1 : Side.right.sign * x = x := by simp [Side.sign]
    rw [e1]; show l.chart (pt _) = _
    rw [hl.chart _ (p1 x hx), W.right _ hx]
  have iL := ray_image hS.str.lc hi.1.2.2.1 cσ mσ vL cc.t0I cc.t1I (hC.en.trans (by rw [cc.opening])) (hC.ex.trans (by rw [cc.closing]))
  have iR := ray_image hS.str.la hi.1.2.2.1 W.rc W.rm vR cc.s0I cc.s1I hC.en hC.ex
  -- the runs
  have gen : ∀ {b : Passage} {ε ι : ℝ → ℝ} (_ : Clk b ε ι) (s : Side) (w : ℝ → ℝ) (p q : ℝ), ContinuousOn w (Ioi 0) → StrictMonoOn w (Ioi 0) →
      p ∈ Icc (0:ℝ) 1 → q ∈ Icc (0:ℝ) 1 → p < q → (fun x => Real.sigmoid (w x)) '' Ioi 0 = Ioo p q →
      (∀ x > 0, l.chart (realPt (s.sign * x)) = pt (pk (b.pos (w x)))) →
        RunsAlong (prc l) s (pj b) (ε p) (ε q) (fun x => ε (Real.sigmoid (w x))) := by
    intro b ε ι hb s w p q h1 h2 hp hq hpq h3 h4
    refine ⟨(hb.te hp).1, hb.me hp hq hpq, (hb.te hq).2, ?_, ?_, ?_, fun x hx => ?_⟩
    · exact hb.ce.comp (continuous_sigmoid.comp_continuousOn h1) fun x _ => Ioo_subset_Icc_self (sig_mem _)
    · exact fun x hx y hy hxy => hb.me (Ioo_subset_Icc_self (sig_mem _)) (Ioo_subset_Icc_self (sig_mem _)) (Real.sigmoid_strictMono (h2 hx hy hxy))
    · rw [← image_image ε (fun x => Real.sigmoid (w x)), h3]
      refine Subset.antisymm ?_ fun t ht => ?_
      · rintro _ ⟨t, ht, rfl⟩
        have hI : t ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩
        exact ⟨hb.me hp hI ht.1, hb.me hI hq ht.2⟩
      · have hI : t ∈ Icc (0:ℝ) 1 := ⟨(hb.te hp).1.trans ht.1.le, ht.2.le.trans (hb.te hq).2⟩
        refine ⟨ι t, ⟨?_, ?_⟩, hb.ei t hI⟩
        · have := hb.mi (hb.te hp) hI ht.1; rwa [hb.ie p hp] at this
        · have := hb.mi hI (hb.te hq) ht.2; rwa [hb.ie q hq] at this
    · show expPacked (l.chart _) = _
      rw [h4 x hx, hb.run _ (Ioo_subset_Icc_self (sig_mem _)), arc_sig]
  refine ⟨fun s => s.select (fun x => e (Real.sigmoid (σ (-x)))) (fun x => e' (Real.sigmoid (τ x))), fun s => ?_, fun x hx => ⟨?_, ?_⟩⟩
  rotate_left
  · show c.pos (N29_5Fin.lt (i (e (Real.sigmoid (σ (-x)))))) = _
    rw [hc.ie _ (Ioo_subset_Icc_self (sig_mem _)), lt_sig, W.left _ (neg_lt_zero.2 hx)]
  · show a.pos (N29_5Fin.lt (i' (e' (Real.sigmoid (τ x))))) = _
    rw [ha.ie _ (Ioo_subset_Icc_self (sig_mem _)), lt_sig, W.right _ hx]
  cases s
  · refine ⟨⟨hE, ?_, ?_⟩, gen hc .left _ t₀ t₁ cσ mσ cc.t0I cc.t1I cc.tlt iL vL⟩
    · show expPacked l.entry = (pj c).run (e t₀)
      rw [hc.run _ cc.t0I, hC.en, cc.opening]
    · show expPacked l.exit = (pj c).run (e t₁)
      rw [hc.run _ cc.t1I, hC.ex, cc.closing]
  · refine ⟨⟨hE, ?_, ?_⟩, gen ha .right _ s₀ s₁ W.rc W.rm cc.s0I cc.s1I cc.slt iR vR⟩
    · show expPacked l.entry = (pj a).run (e' s₀)
      rw [ha.run _ cc.s0I, hC.en]
    · show expPacked l.exit = (pj a).run (e' s₁)
      rw [ha.run _ cc.s1I, hC.ex]

end MoT.S28K1
