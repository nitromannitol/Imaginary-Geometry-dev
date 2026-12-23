import IGBlueprint.Lib.N48_6FinShc
import IGBlueprint.Lib.N48_6FinRun

/-!
# Node 48.6: the value of the path at a time, by a code of the lens

`Rv`: the relation between the walls, the field, and a code of a lens with the value of the path at the time `1 - y`. `rv_val`: the relation
fixes the value. `rv_ex`: off the contacts of the walls there is a code.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_injOn)
open IGBlueprint.Lib.N29_7Fin (LiftOK arg_const)
open IGBlueprint.Lib.N29_8Plane (Hs Cd toCode ext0 ext0_eq fld fld0 fld0_eq Conf Key)
open IGBlueprint.Lib.N42_4Fin (Lq Eq2 Rl Vl Gd code_eq image2 rl_unique rl_exists exists_key2 lens_arg2 dn fr dn_lim fr_lim half_cl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {p : Seed} {l : Lens} {d : Walls} {ℓ : Walls → Lq} {n j : ℕ} {k : ℤ} {y : ℝ} {μ : Measure PlaneField} {h : PlaneField}
  {G : ℕ → Set Cd} {c : Cd} {e : Eq2} {v : Sph}

/-- **The relation between the data and the value of the path.** -/
structure Rv (K : ℝ) (p : Seed) (G : ℕ → Set Cd) (y : ℝ) (n j : ℕ) (k : ℤ) (q : Lq) (μ : Measure PlaneField) (h : PlaneField)
    (c : Cd) (e : Eq2) (v : Sph) : Prop where
  rl : Rl n j k q c e
  gap : c ∈ G n
  law : μ.map (fun g => fld0 p 0 (g, c)) = (gapHeights p.q).law
  mem : y ∈ Ioo e.1.1 e.1.2
  lim : Lm c.1.1 (exchange ((graphPath K (criticalPair K) (sgn K (fld0 p 0 (h, c)))).run ((e.1.2 - y) / (e.1.2 - e.1.1)))) v

/-- The sets `G n` see the point `n` in the gap. -/
def Seen (G : ℕ → Set Cd) : Prop := ∀ (n : ℕ) (c : Cd), ProperLine c.2.1.1 → ProperLine c.2.1.2 →
  (c ∈ G n ↔ denseSeq ℂ n ∈ upSet c.2.1.1 ∩ downSet c.2.1.2)

/-- The ends of a lens and the ends of its code. -/
theorem ends_eq (HS : Str (wallLines p d).1 (wallLines p d).2) (hv : l.valid) (hL : LiftOK l) {F : C(Hs, ℂ)} (hF : ∀ z ∈ H, ext0 F z = l.liftMap z)
    {s₀ s₁ : ℝ} (h0 : s₀ ∈ Icc (0:ℝ) 1) (h1 : s₁ ∈ Icc (0:ℝ) 1) (hen : l.entry = pt (lineArc (wallLines p d).1.pos s₀))
    (hex : l.exit = pt (lineArc (wallLines p d).1.pos s₁)) (hE : N42_4Fin.Ends2 (wallLines p d).1.pos (wallLines p d).2.pos F e) :
    e.1.1 = s₀ ∧ e.1.2 = s₁ := by
  have key : ∀ {u : ℕ → Hs} {x₀ : Sph} {s s' : ℝ}, x₀ ∈ closure half → Tendsto (fun m => pt (u m)) atTop (𝓝 x₀) → s ∈ Icc (0:ℝ) 1 →
      s' ∈ Icc (0:ℝ) 1 → l.chart x₀ = pt (lineArc (wallLines p d).1.pos s') →
      Tendsto (fun m => pk (F (u m))) atTop (𝓝 (lineArc (wallLines p d).1.pos s)) → s = s' := by
    intro u x₀ s s' hx hu hs hs' e1 ht
    have h1 := (hv.2.2.1 x₀ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun m => half_cl (u m).2⟩)
    have h2 : Tendsto (fun m => pt (pk (F (u m)))) atTop (𝓝 (pt (lineArc (wallLines p d).1.pos s))) :=
      (OnePoint.continuous_coe.tendsto _).comp ht
    have h3 : (l.chart ∘ fun m => pt (u m)) = fun m => pt (pk (F (u m))) := funext fun m => by
      show l.chart (pt (u m)) = _
      rw [hL.chart _ (N29_7Fin.H_sub (u m).2), ← hF _ (u m).2, ext0_eq _ (u m).2]
    rw [h3, e1] at h1
    exact lineArc_injOn HS.la hs hs' (OnePoint.coe_injective (tendsto_nhds_unique h2 h1))
  refine ⟨key (N4_5.pt_mem_closure_half (by simp)) ((OnePoint.continuous_coe.tendsto _).comp dn_lim) ⟨hE.s0, hE.slt.le.trans hE.s1⟩ h0 hen
    hE.low, key N4_5.pole_mem_closure_half ?_ ⟨hE.s0.trans hE.slt.le, hE.s1⟩ h1 hex hE.high⟩
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  exact fr_lim

/-- The lines of a code. -/
theorem lines_eq (hd : Gd p d) (hv : Vl p ℓ d) (hR : Rl n j k (ℓ d) c e) :
    (c.2.1.1 : ℝ → ℂ) = (wallLines p d).1.pos ∧ (c.2.1.2 : ℝ → ℂ) = (wallLines p d).2.pos :=
  ⟨Rat.denseRange_cast.equalizer c.2.1.1.continuous hd.two.lo.cont (funext fun s => (hR.lineA s).trans (hv.1 s).symm),
    Rat.denseRange_cast.equalizer c.2.1.2.continuous hd.two.up.cont (funext fun s => (hR.lineB s).trans (hv.2 s).symm)⟩

/-- The first point of the list in the projection. -/
theorem first_eq (hd : Gd p d) (hl : l.occupied p d) (hC : N42_4Fin.Chart2 n j (wallLines p d).1.pos (wallLines p d).2.pos c.1.1)
    (hn : denseSeq ℂ n ∈ points l.dom) : sInf {i | planeList i ∈ l.physical} = j := by
  have hV := image2 hd.two.lo hd.two.up hl.1 hC hn
  have hph : l.physical = Complex.exp '' range c.1.1 := by rw [hV]; rfl
  obtain ⟨z, -, hz⟩ := hC.scale
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨j, ?_⟩ fun i hi => not_lt.1 fun hij => ?_)
  · show planeList j ∈ l.physical
    rw [hph]; exact ⟨_, ⟨z, rfl⟩, hz⟩
  · show planeList j ∈ l.physical
    rw [hph]; exact ⟨_, ⟨z, rfl⟩, hz⟩
  · have hi : planeList i ∈ l.physical := hi
    rw [hph] at hi
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hi
    exact hC.first i hij w hw

/-- **A code whose field has the law of the gap is the code of the lens.** -/
theorem rl_lens (hd : Gd p d) (hv : Vl p ℓ d) [IsProbabilityMeasure μ] (hl : l.occupied p d) (hs : l.scaled)
    (hlaw : HasLawOn μ (l.field p 0) (gapHeights p.q).law) (hn : denseSeq ℂ n ∈ points l.dom) (hR : Rl n j k (ℓ d) c e)
    (hc : μ.map (fun g => fld0 p 0 (g, c)) = (gapHeights p.q).law) :
    (∀ z ∈ H, ext0 c.1.1 z = l.liftMap z) ∧ ∀ g, fld0 p 0 (g, c) = l.field p 0 g := by
  obtain ⟨e1, e2⟩ := lines_eq hd hv hR
  have hC := hR.chart; have hE := hR.ends
  rw [e1, e2] at hC hE
  have h1 := code_eq hd.two.lo hd.two.up hd.two.le hd.inj hl.1 hs hn (first_eq hd hl hC hn) hC hE
  obtain ⟨a1, a2⟩ := lens_arg2 hl.1.1
  have hAc : ContinuousOn (ext0 c.1.2) H := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact c.1.2.continuous.congr fun z => (ext0_eq _ z.2).symm
  have hde : ∀ z ∈ H, deriv (ext0 c.1.1) z = deriv l.liftMap z := fun z hz =>
    Filter.EventuallyEq.deriv_eq (by filter_upwards [N29_8Plane.isOpen_Hp.mem_nhds hz] with w hw using h1 w hw)
  obtain ⟨m, hm⟩ := arg_const N29_7Fin.convex_H.isPreconnected hAc a1
    (fun z hz => hR.arg.argOf hC.diff hC.injOn hz) (fun z hz => by rw [hde z hz]; exact a2 z hz)
  have hL := hd.lift hl
  have hi : InjOn l.project H := fun z hz w hw h =>
    (hL.inj.mono N29_7Fin.H_sub) hz hw (hd.inj (N42_4Fin.dom_gap hl.1 (hL.maps hz)) (N42_4Fin.dom_gap hl.1 (hL.maps hw)) h)
  have hf : ∀ g, fld0 p 0 (g, c) = shift (l.field p 0 g) (-(p.σ * (m * (2 * π)))) := fun g =>
    (fld0_eq p 0 (show c ∈ Conf from ⟨hC.diff, hC.inj⟩) g).trans (fld_turn (c := toCode c) hl.1.1 hi h1 hm g)
  have : IsProbabilityMeasure (gapHeights p.q).law := hlaw.2 ▸ (Measure.isProbabilityMeasure_map_iff hlaw.1).2 inferInstance
  have h2 : (gapHeights p.q).law.map (fun f => shift f (-(p.σ * (m * (2 * π))))) = (gapHeights p.q).law := by
    conv_lhs => rw [← hlaw.2]
    rw [AEMeasurable.map_map_of_aemeasurable (N42_4Fin.meas_shift _).aemeasurable hlaw.1, ← hc]
    congr 1
    funext g; exact (hf g).symm
  have h3 := shift_fix h2
  refine ⟨h1, fun g => ?_⟩
  rw [hf g, h3, N25_2Pin.shift_zero]

variable {T : Set Lens} {u w : Lens → ℝ}

/-- **The relation fixes the value.** -/
theorem rv_val (hG : Seen G) (hd : Gd p d) (hv : Vl p ℓ d) [IsProbabilityMeasure μ] (hs : sectorShape K p d)
    (hlaw : ∀ l : Lens, l.occupied p d → HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (hT : ∀ l ∈ T, l.occupied p d ∧ l.scaled) (HF : Fam (wallLines p d).1 (wallLines p d).2 T (crd K p h))
    (W : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).1.pos (Con (wallLines p d).1 (wallLines p d).2) u w)
    (hR : Rv K p G y n j k (ℓ d) μ h c e v) :
    v = can T (crd K p h) (wallLines p d).1.pos (Con (wallLines p d).1 (wallLines p d).2) u w y := by
  obtain ⟨e1, e2⟩ := lines_eq hd hv hR.rl
  have hg := (hG n c (e1 ▸ hd.two.lo) (e2 ▸ hd.two.up)).1 hR.gap
  rw [e1, e2] at hg
  -- the lens at the point
  obtain ⟨l₀, hl0, -, hdom⟩ := hs.2.2.2.2.1 _ ⟨_, hg, rfl⟩
  obtain ⟨l, hl, hll⟩ := HF.all l₀ hl0.1
  have hn : denseSeq ℂ n ∈ points l.dom := by
    rw [hll, hdom]; exact mem_connectedComponentIn hg
  obtain ⟨hlo, hls⟩ := hT l hl
  obtain ⟨h1, h2⟩ := rl_lens hd hv hlo hls (hlaw l hlo) hn hR.rl hR.law
  have hE := hR.rl.ends
  rw [e1, e2] at hE
  obtain ⟨h3, h4⟩ := ends_eq HF.str hlo.1.1 (hd.lift hlo) h1 (W.Zs (W.uZ l hl)) (W.Zs (W.wZ l hl)) (W.en l hl) (W.ex l hl) hE
  have hy := hR.mem
  have hlm := hR.lim
  rw [h3, h4] at hy hlm
  rw [h2 h] at hlm
  obtain ⟨h5, h6⟩ := frac_mem hy
  have h7 := can_lens (B := crd K p h) W hl h5
  rw [h6] at h7
  rw [h7]
  exact (lm_iff hlo.1.1 (hd.lift hlo) h1 (HF.mem_cl hl (Ioo_subset_Icc_self h5))).1 hlm

/-- **There is a code off the contacts of the walls.** -/
theorem rv_ex (hG : Seen G) (hd : Gd p d) (hv : Vl p ℓ d) [IsProbabilityMeasure μ]
    (hlaw : ∀ l : Lens, l.occupied p d → HasLawOn μ (l.field p 0) (gapHeights p.q).law)
    (hT : ∀ l ∈ T, l.occupied p d ∧ l.scaled) (HF : Fam (wallLines p d).1 (wallLines p d).2 T (crd K p h))
    (W : Wal (wallLines p d).1 (wallLines p d).2 T (wallLines p d).1.pos (Con (wallLines p d).1 (wallLines p d).2) u w)
    (hy : y ∈ Icc (0:ℝ) 1) (hyZ : y ∉ Con (wallLines p d).1 (wallLines p d).2) :
    ∃ n j k c e v, Rv K p G y n j k (ℓ d) μ h c e v := by
  obtain ⟨l, hl, hyl⟩ := W.gap y hy hyZ
  obtain ⟨hlo, hls⟩ := hT l hl
  have hL := hd.lift hlo
  obtain ⟨n, j, k, hk⟩ := exists_key2 hL hls
  obtain ⟨c, e, hR⟩ := rl_exists hd hv hlo hls hk
  obtain ⟨h1, h2⟩ := rl_unique hd hv hlo hls hk hR
  obtain ⟨e1, e2⟩ := lines_eq hd hv hR
  have hE := hR.ends
  rw [e1, e2] at hE
  obtain ⟨h3, h4⟩ := ends_eq HF.str hlo.1.1 hL h1 (W.Zs (W.uZ l hl)) (W.Zs (W.wZ l hl)) (W.en l hl) (W.ex l hl) hE
  have h5 : ∀ g, fld0 p 0 (g, c) = l.field p 0 g := fun g => (fld0_eq p 0 (show c ∈ Conf from ⟨hR.chart.diff, hR.chart.inj⟩) g).trans (h2 g)
  refine ⟨n, j, k, c, e, _, hR, (hG n c (e1 ▸ hd.two.lo) (e2 ▸ hd.two.up)).2 ?_, ?_, ?_, (lm_iff hlo.1.1 hL h1 ?_).2 rfl⟩
  · rw [e1, e2]; exact N42_4Fin.dom_gap hlo.1 hk.pt
  · rw [← (hlaw l hlo).2]
    congr 1
    funext g; exact h5 g
  · rw [h3, h4]; exact hyl
  · rw [h3, h4, h5]
    exact HF.mem_cl hl (Ioo_subset_Icc_self (frac_mem hyl).1)

end IGBlueprint.Lib.N48_6Fin
