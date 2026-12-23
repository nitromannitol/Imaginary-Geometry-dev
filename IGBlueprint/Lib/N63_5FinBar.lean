import IGBlueprint.Lib.N63_5FinPsi
import IGBlueprint.Lib.N63_5FinCrs
import IGBlueprint.Lib.N9_3FinOrient

/-!
# Node 63.5: there is no stop before the switch

`no_early`: before the time of the switch the bank is not in the stop set. A point of the stop set between `0` and the switch would be cut off by the
lift of a path in the common disk between two points of the fresh shore. A point beyond the switch would cut off, with the lift of a path from the old to
the fresh shore, the ray after the switch from its next visit of the closing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_half exchange_up)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N60_4Fin (run_cont)

variable {d : Host} {s : Side} {F : Sph → ℂ} {Z : Curve} {ρ : ℝ → ℝ} {T e : ℝ}

/-- The bank goes to infinity in the logarithmic coordinate. -/
theorem Par.inf (P : Par d s F Z ρ T e) : Tendsto (fun t => lg (Z.run t)) (𝓝[>] 0) (Bornology.cobounded ℂ) := by
  have h1 : Tendsto (fun t => wc (Z.run t)) (𝓝[>] 0) (Bornology.cobounded ℂ) := by
    refine N9_3Fin.tendsto_coe_cobounded ?_
    have h2 : Tendsto (fun t => exchange (Z.run t)) (𝓝[>] 0) (𝓝 pole) := by
      have h3 := (N17_2Rev.continuous_exchange.comp (run_cont Z)).tendsto 0
      simp only [Function.comp_apply] at h3
      rw [show Z.run 0 = pt 0 from P.start, N7_1C.exchange_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact N59_2Fin.exchange_eq (P.ne0 ht)
  rw [← tendsto_norm_atTop_iff_cobounded] at h1 ⊢
  refine h1.congr fun t => ?_
  unfold lg; rw [norm_mul, Complex.norm_I, one_mul]

section
variable (h : Hs d) (hF : Lif d F) (P : Par d s F Z ρ T e) (R : Rd d s)
include h hF R

omit R in
/-- The points of the lift which are over the open lower disk. -/
theorem mis_lift (R : Rd d s) {p : Sph} (hp : p ∈ closure half) (hV : outD d p ∈ onSphere (d.V.window d.u)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {τ : ℂ}
    (hτ : Ch d (up τ) = (d.b.arm d.j s).run r) : τ ≠ F p := fun e => by
  rw [e, hF.ovr' h hp] at hτ
  exact disjoint_left.1 R.mis ⟨r, hr, rfl⟩ (hτ ▸ hV)

omit hF R in
theorem seg_V {a x t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : outD d (seg a x t) ∈ onSphere (d.V.window d.u) :=
  (N63_1Fin.outD_mem h.R (seg_half ht)).2

include P

omit h hF R in
theorem Par.rho_mem {t : ℝ} (ht : t ∈ Icc 0 T) : ρ t ∈ Icc 0 e := by
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, P.T0.le⟩
  have mT : T ∈ Icc 0 T := ⟨P.T0.le, le_rfl⟩
  exact ⟨P.zero ▸ P.mono.monotoneOn m0 ht ht.1, P.last ▸ P.mono.monotoneOn ht mT ht.2⟩

omit h hF R in
theorem Par.e0 : 0 < e := by
  have := P.mono ⟨le_rfl, P.T0.le⟩ ⟨P.T0.le, le_rfl⟩ P.T0
  rwa [P.zero, P.last] at this

/-- **Case 1: a point between `0` and the switch.** -/
theorem early_one {t : ℝ} (ht : t ∈ Ioo 0 T) {p x₁ x₂ : ℝ} (hp : lg (Z.run t) = p * Complex.I)
    (h1 : (F (realPt x₁)).re = 0) (h2 : (F (realPt x₂)).re = 0) (v1 : outD d (realPt x₁) ∈ onSphere (d.V.window d.u))
    (v2 : outD d (realPt x₂) ∈ onSphere (d.V.window d.u)) (hs : ((F (realPt x₁)).im - p) * ((F (realPt x₂)).im - p) < 0) : False := by
  have ht1 : ∀ r ∈ Ioc (0 : ℝ) 1, t * r ∈ Ioc (0 : ℝ) 1 ∧ t * r ∈ Icc 0 T := fun r hr => by
    have a1 : t * r ≤ t := by nlinarith [ht.1, hr.2]
    have a2 := mul_pos ht.1 hr.1
    exact ⟨⟨a2, a1.trans (ht.2.le.trans P.T1)⟩, a2.le, a1.trans ht.2.le⟩
  obtain ⟨r, hr, r', hr', e1⟩ := cross_inf (P := fun r => lg (Z.run (t * r))) (Q := fun r => F (seg x₁ x₂ r))
    (P.lg_cont.comp (by fun_prop) fun r hr => (ht1 r hr).1) (hF.cont.comp (seg_cont _ _).continuousOn fun r hr => seg_cl hr)
    (fun r hr => P.lg_le (ht1 r hr).1) (fun r hr => hF.re _ (seg_cl hr)) (f := p) (p := (F (realPt x₁)).im) (x := (F (realPt x₂)).im)
    (P.inf.comp (tendsto_nhdsWithin_iff.2 ⟨by
      have : Tendsto (fun r : ℝ => t * r) (𝓝 0) (𝓝 (t * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos ht.1 hr⟩))
    (by simp only [mul_one]; exact hp) (by simp only [seg_zero]; exact Lif.eq_im h1) (by simp only [seg_one]; exact Lif.eq_im h2) hs
  have e2 : lg (Z.run (t * r)) = F (seg x₁ x₂ r') := e1
  have hV : outD d (seg x₁ x₂ r') ∈ onSphere (d.V.window d.u) := by
    rcases hr'.1.eq_or_lt with h0 | h0
    · rw [← h0, seg_zero]; exact v1
    rcases hr'.2.eq_or_lt with h3 | h3
    · rw [h3, seg_one]; exact v2
    · exact seg_V h ⟨h0, h3⟩
  obtain ⟨a1, a2⟩ := ht1 r hr
  refine mis_lift h hF R (seg_cl hr') hV (r := ρ (t * r)) ?_ (by rw [P.lg_run a1]; exact (P.ray _ a2).symm) e2
  have := P.rho_mem a2
  exact ⟨this.1, this.2.trans P.e1.le⟩

/-- **Case 2: a point beyond the switch.** -/
theorem early_two {t : ℝ} (ht : t ∈ Ioo 0 T) {p x : ℝ} (hp : lg (Z.run t) = p * Complex.I) (hpJ : p ∈ Jax d.q)
    (h1 : (F (realPt x)).re = 0) (hxJ : (F (realPt x)).im ∈ Jax d.q) (v1 : outD d (realPt x) ∈ onSphere (d.V.window d.u))
    (hs : (p - (F (foot d s)).im) * ((F (realPt x)).im - (F (foot d s)).im) < 0) : False := by
  obtain ⟨𝓁, l1, l2, l3⟩ := R.log
  obtain ⟨Ψ, ψ1, ψ2⟩ := exists_psi h
  set A := d.b.arm d.j s with hA
  have mT : T ∈ Icc 0 T := ⟨P.T0.le, le_rfl⟩
  have mT' : T ∈ Ioc (0 : ℝ) 1 := ⟨P.T0, P.T1⟩
  have e0 := P.e0
  have hτ : (F (foot d s)).re ≤ 0 := hF.re _ (foot_cl d s)
  have he : Ch d (up (F (foot d s))) = A.run e := by
    rw [← P.top, P.lg_run mT', ← P.last]; exact (P.ray T mT).symm
  -- the next visit of the closing point
  have hcl : A.run e ∈ closure (onSphere (d.C.window d.z)) := by
    rw [← he]
    show d.inC (coverIn d.q (up (F (foot d s)))) ∈ _
    exact closure_mono (show d.inC '' half ⊆ onSphere (d.C.window d.z) from image_subset_iff.2 fun x hx => h.X.extC.1.2.2.1.mapsTo hx)
      (h.X.extC.2.image_closure ⟨_, cov_cl h (N60_2Fin.up_closure hτ), rfl⟩)
  obtain ⟨T', hT', hc', hb⟩ := R.exi e ⟨e0, P.e1⟩ hcl
  obtain ⟨L, L1, L2, L3⟩ := ray_lift h l1 l3 e0 hT'.1 hT'.2 hc' hτ he
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the closing point is over infinity
  have b1 : coverIn d.q (up (L 1)) = pole := by
    have h3 := (L3 1 m1).2
    rw [mul_one, add_sub_cancel] at h3
    exact h.hc.2.2.2.1 (cov_cl h (N60_2Fin.up_closure (L3 1 m1).1)) N17_2Chart.pole_mem (h3.trans hb)
  have b2 : (L 1).re = 0 := by
    refine le_antisymm (L3 1 m1).1 (not_lt.1 fun h3 => ?_)
    obtain ⟨v, hv, e3⟩ := up_half h3
    have h4 := N50_2Fin.coverIn_mem h.S.q_mem hv
    rw [e3, b1] at h4
    obtain ⟨w, -, e4⟩ := h4
    exact OnePoint.coe_ne_infty _ e4
  have b3 : L 1 = (L 1).im * Complex.I := by apply Complex.ext <;> simp [b2]
  set m := (L 1).im with hm
  have b4 : m ∉ Jax d.q := by rw [b3] at b1; exact pole_J b1
  set f := (F (foot d s)).im with hf
  set x' := (F (realPt x)).im with hx'
  have b5 : f ∈ Jax d.q := hF.foot_J h s
  have b6 : 0 < (p - m) * (x' - m) := by
    rcases le_or_gt m (-(2 * d.q.arg)) with h3 | h3
    · exact mul_pos (by linarith [hpJ.1]) (by linarith [hxJ.1])
    · have h4 : 2 * π - 2 * d.q.arg ≤ m := not_lt.1 fun h5 => b4 ⟨h3, h5⟩
      exact mul_pos_of_neg_of_neg (by linarith [hpJ.2]) (by linarith [hxJ.2])
  -- the ray after the switch does not come back to the bank before the switch
  have key : ∀ t₁ ∈ Ioo 0 T, ∀ r ∈ Icc (0 : ℝ) 1, L r ≠ lg (Z.run t₁) := by
    intro t₁ ht₁ r hr h3
    have s1 : Icc t₁ T ⊆ Ioc (0 : ℝ) 1 := fun v hv => ⟨ht₁.1.trans_le hv.1, hv.2.trans P.T1⟩
    have s2 : Icc t₁ T ⊆ Icc 0 T := fun v hv => ⟨ht₁.1.le.trans hv.1, hv.2⟩
    have m1' : t₁ ∈ Icc 0 T := ⟨ht₁.1.le, ht₁.2.le⟩
    have r0 : ∀ v ∈ Icc t₁ T, ρ v ∈ Ioo (0 : ℝ) 1 := fun v hv => ⟨by
      have := P.mono ⟨le_rfl, P.T0.le⟩ (s2 hv) (ht₁.1.trans_le hv.1)
      rwa [P.zero] at this, (P.rho_mem (s2 hv)).2.trans_lt P.e1⟩
    have h4 := log_rel h ψ1 ψ2 l1 l3 (P.lg_cont.mono s1) (fun v hv => P.lg_le (s1 hv)) (P.cont.mono s2) r0
      (fun v hv => by rw [P.lg_run (s1 hv)]; exact P.ray v (s2 hv)) (r := T) ⟨ht₁.2.le, le_rfl⟩
    have s3 : MapsTo (fun v => e + (T' - e) * v) (Icc 0 1) (Icc e T') := fun v hv => ⟨by nlinarith [hv.1, hT'.1], by nlinarith [hv.2, hT'.1]⟩
    have h5 := log_rel h ψ1 ψ2 l1 l3 (a := L) (ρ := fun v => e + (T' - e) * v) L1 (fun v hv => (L3 v hv).1) (by fun_prop)
      (fun v hv => ⟨e0.trans_le (s3 hv).1, (s3 hv).2.trans_lt hT'.2⟩) (fun v hv => (L3 v hv).2.symm) hr
    simp only [mul_zero, add_zero] at h5
    rw [L2, h3] at h5
    rw [P.top, P.last] at h4
    have h6 : 𝓁 (ρ t₁) = 𝓁 (e + (T' - e) * r) := by linear_combination h4 + h5
    have h7 := l2 (r0 t₁ ⟨le_rfl, ht₁.2.le⟩) ⟨e0.trans_le (s3 hr).1, (s3 hr).2.trans_lt hT'.2⟩ h6
    have h8 := P.mono m1' mT ht₁.2
    rw [P.last, h7] at h8
    linarith [(s3 hr).1]
  -- the path from the stop to the fresh shore
  obtain ⟨r₁, hr₁, a, ha⟩ := P.old t ht.2
  have s4 : ∀ v ∈ Icc (0 : ℝ) 1, t + (r₁ - t) * v ∈ Ioo 0 T := fun v hv =>
    ⟨by nlinarith [ht.1, hv.1, hr₁.1], by nlinarith [hv.2, hr₁.1, hr₁.2]⟩
  obtain ⟨k, k1, k2, k3, k4⟩ := glue (f := fun v => lg (Z.run (t + (r₁ - t) * v))) (g := fun v => F (seg a x v))
    (P.lg_cont.comp (by fun_prop) fun v hv => ⟨(s4 v hv).1, (s4 v hv).2.le.trans P.T1⟩) (hF.cont.comp (seg_cont _ _).continuousOn fun r hr => seg_cl hr)
    (by simp only [mul_one, add_sub_cancel, seg_zero]; exact ha)
  simp only [mul_zero, add_zero] at k2
  simp only [seg_one] at k3
  have k5 : ∀ v ∈ Icc (0 : ℝ) 1, (k v).re ≤ 0 := fun v hv => by
    rcases k4 v hv with ⟨r, hr, e3⟩ | ⟨r, hr, e3⟩
    · rw [e3]; exact P.lg_le ⟨(s4 r hr).1, (s4 r hr).2.le.trans P.T1⟩
    · rw [e3]; exact hF.re _ (seg_cl hr)
  have hfm : f ≠ m := fun h3 => b4 (h3 ▸ b5)
  obtain ⟨r, hr, r', hr', e1⟩ := cross_left (P := L) (Q := k) L1 k1 (fun v hv => (L3 v hv).1) k5 hfm
    (by rw [L2]; exact Lif.eq_im (hF.foot_re h s)) b3 (k2.trans hp) (k3.trans (Lif.eq_im h1)) (by
      rw [show (p - f) * (p - m) * ((x' - f) * (x' - m)) = (p - f) * (x' - f) * ((p - m) * (x' - m)) by ring]
      exact mul_neg_of_neg_of_pos hs b6)
  rcases k4 r' hr' with ⟨v, hv, e3⟩ | ⟨v, hv, e3⟩
  · exact key _ (s4 v hv) r hr (e1.trans e3)
  rcases hv.1.eq_or_lt with h0 | h0
  · rw [← h0, seg_zero, ← ha] at e3
    exact key r₁ ⟨ht.1.trans hr₁.1, hr₁.2⟩ r hr (e1.trans e3)
  · have hV : outD d (seg a x v) ∈ onSphere (d.V.window d.u) := by
      rcases hv.2.eq_or_lt with h3 | h3
      · rw [h3, seg_one]; exact v1
      · exact seg_V h ⟨h0, h3⟩
    refine mis_lift h hF R (seg_cl hv) hV (r := e + (T' - e) * r) ?_ (L3 r hr).2 (e1.trans e3)
    exact ⟨by nlinarith [hr.1, hT'.1], by nlinarith [hr.2, hT'.1, hT'.2]⟩

/-- **There is no stop before the switch.** -/
theorem no_early {t : ℝ} (ht : t ∈ Ioo 0 T) : Z.run t ∉ N56_9Fin.stopSet .bare s.opp (s.select 0 (-1)) d.q := fun hs => by
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans P.T1⟩
  rw [← P.lg_run ht1] at hs
  obtain ⟨p1, p2, p3⟩ := of_stop h.S.q_mem (P.lg_le ht1) hs
  set p := (lg (Z.run t)).im with hp
  set f := (F (foot d s)).im with hf
  have hpf : p ≠ f := fun e1 => ht.2.ne (P.lg_inj ht1 ⟨P.T0, P.T1⟩ (by rw [p1, P.top, Lif.eq_im (hF.foot_re h s), ← hf, e1]))
  have fr := fun (s : Side) {x : ℝ} (hx : realPt x ∈ fresh d s) => (⟨hF.fresh_re h hx, hF.fresh_line h hx⟩ :
    (F (realPt x)).re = 0 ∧ (F (realPt x)).im ∈ Jax d.q ∧ (F (realPt x)).im ∈ s.opp.ray)
  by_cases h0 : foot d s = pole
  · -- the switch is at the opening: the fresh shore of the other side
    have f0 : f = 0 := by rw [hf, h0, hF.inf]; rfl
    have h1 : foot d s.opp ≠ pole := fun h1 => by
      have a1 := (N63_1Fin.ft_pole s).1 h0
      have a2 := (N63_1Fin.ft_pole s.opp).1 h1
      have he := N63_1Fin.depths h.R
      have := he.lt
      cases s
      · rw [show depth d .right = 0 from a1, show depth d .left = 0 from a2] at this; exact lt_irrefl _ this
      · rw [show depth d .left = 0 from a1, show depth d .right = 0 from a2] at this; exact lt_irrefl _ this
    have h2 := N56_9Fin.ray_ne (hF.foot_line h h1)
    obtain ⟨x, x1, x2, -⟩ := hF.fresh_val h h1 (α := min (F (foot d s.opp)).im 0) (β := max (F (foot d s.opp)).im 0)
      (min_lt_max.2 h2) Ioo_subset_Icc_self
    obtain ⟨y1, y2, y3⟩ := fr _ x1
    refine early_two h hF P R ht p1 p2 y1 y2 x2 ?_
    rw [← hf, f0, sub_zero, sub_zero]
    rw [mem_ray] at p3 y3
    cases s <;> simp only [Side.sign, Side.opp] at p3 y3 <;> nlinarith
  · have f1 := hF.foot_line h h0
    have f1' := f1
    rw [← hf] at f1'
    rw [mem_ray] at p3 f1'
    rcases lt_or_gt_of_ne hpf with h3 | h3 <;> rcases lt_trichotomy 0 p with h4 | h4 | h4
    · -- `0 < p < f`
      obtain ⟨x, x1, x2, x3⟩ := hF.fresh_val h h0 (α := 0) (β := p) h4 (by rw [← hf]; exact fun v hv => mem_uIcc.2 (.inr ⟨hv.1.le, by linarith [hv.2]⟩))
      obtain ⟨y, y1, y2, y3⟩ := hF.fresh_val h h0 (α := p) (β := f) h3 (by rw [← hf]; exact fun v hv => mem_uIcc.2 (.inr ⟨by linarith [hv.1], hv.2.le⟩))
      exact early_one h hF P R ht p1 (fr s x1).1 (fr s y1).1 x2 y2 (mul_neg_of_neg_of_pos (by linarith [x3.2]) (by linarith [y3.1]))
    · rw [← h4, mul_zero] at p3; exact lt_irrefl _ p3
    · -- `p < 0`, `p < f`
      have h5 : f < 0 := by cases s <;> simp only [Side.sign, Side.opp] at p3 f1' <;> linarith
      obtain ⟨x, x1, x2, x3⟩ := hF.fresh_val h h0 (α := f) (β := 0) h5 (by rw [← hf]; exact fun v hv => mem_uIcc.2 (.inl ⟨hv.1.le, hv.2.le⟩))
      exact early_two h hF P R ht p1 p2 (fr s x1).1 (fr s x1).2.1 x2 (mul_neg_of_neg_of_pos (by linarith) (by linarith [x3.1]))
    · have h5 : 0 < f := by cases s <;> simp only [Side.sign, Side.opp] at p3 f1' <;> linarith
      obtain ⟨x, x1, x2, x3⟩ := hF.fresh_val h h0 (α := 0) (β := f) h5 (by rw [← hf]; exact fun v hv => mem_uIcc.2 (.inr ⟨hv.1.le, hv.2.le⟩))
      exact early_two h hF P R ht p1 p2 (fr s x1).1 (fr s x1).2.1 x2 (mul_neg_of_pos_of_neg (by linarith) (by linarith [x3.2]))
    · rw [← h4, mul_zero] at p3; exact lt_irrefl _ p3
    · obtain ⟨x, x1, x2, x3⟩ := hF.fresh_val h h0 (α := p) (β := 0) h4 (by rw [← hf]; exact fun v hv => mem_uIcc.2 (.inl ⟨by linarith [hv.1], hv.2.le⟩))
      obtain ⟨y, y1, y2, y3⟩ := hF.fresh_val h h0 (α := f) (β := p) h3 (by rw [← hf]; exact fun v hv => mem_uIcc.2 (.inl ⟨hv.1.le, by linarith [hv.2]⟩))
      exact early_one h hF P R ht p1 (fr s x1).1 (fr s y1).1 x2 y2 (mul_neg_of_pos_of_neg (by linarith [x3.1]) (by linarith [y3.2]))

end

end IGBlueprint.Lib.N63_5Fin
