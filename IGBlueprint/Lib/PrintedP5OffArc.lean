import IGBlueprint.Lib.PrintedP5ArcRead
import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N30_4FinBanBk
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# IG IV, Theorem 1.7: the values across an arc of the line

A mean `M` which is harmonic off a closed set `K₀` with the arc, and which has at common banks the values of the ordinary
rays, is odd across the arc after the values of the ray `E` of the arc are taken off (`offArc_of_reads`).

The other parts of `K₀` may touch the arc. So the limits are taken along the given half disk, which is smaller near a point
of the diameter (`tendsto_chart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

/-- **Smaller half disks.** A limit at a point of the diameter is checked in half disks round the point, as small as one
likes. -/
theorem tendsto_chart {f : ℂ → ℂ} {R y c : ℝ} (hf : N30_4Fin.Chart f R) (hy : y ∈ Ioo (-R) R) {O : Set ℂ}
    (hO : O ∈ 𝓝 (f y)) {g : ℂ → ℝ}
    (h : ∀ (f' : ℂ → ℂ) (R' : ℝ), N30_4Fin.Chart f' R' →
      (∀ y' ∈ Ioo (-R') R', f' (y' : ℂ) ∈ O ∧ ∃ x ∈ Ioo (-R) R, f' (y' : ℂ) = f (x : ℂ)) →
      (∀ z ∈ halfDisk R', f' z ∈ O ∧ ∃ x ∈ halfDisk R, f' z = f x) →
      Tendsto (fun z => g (f' z)) (𝓝[IGBlueprint.H] ((0 : ℝ) : ℂ)) (𝓝 c)) :
    Tendsto (fun z => g (f z)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 c) := by
  have hyR : |y| < R := abs_lt.2 hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hf.cont _ (N30_4Fin.real_mem_closure hy)) hO)
  obtain ⟨R', h0, h1, h2⟩ : ∃ R' > 0, R' ≤ δ ∧ R' ≤ R - |y| :=
    ⟨_, lt_min hδ (sub_pos.2 hyR), min_le_left _ _, min_le_right _ _⟩
  have m1 : MapsTo (fun w : ℂ => (y : ℂ) + w) (halfDisk R') (halfDisk R) := fun w hw => by
    obtain ⟨k1, k2⟩ := N30_2Fin.mem_halfDisk.1 hw
    refine N30_2Fin.mem_halfDisk.2 ⟨by simpa using k1, ?_⟩
    have k3 := norm_add_le (y : ℂ) w
    rw [Complex.norm_real, Real.norm_eq_abs] at k3
    linarith
  have hcont : Continuous fun w : ℂ => (y : ℂ) + w := continuous_const.add continuous_id
  have m2 : MapsTo (fun w : ℂ => (y : ℂ) + w) (closure (halfDisk R')) (closure (halfDisk R)) := m1.closure hcont
  have hch : N30_4Fin.Chart (fun w => f ((y : ℂ) + w)) R' :=
    ⟨h0, hf.cont.comp hcont.continuousOn m2, fun v hv w hw he => add_left_cancel (hf.inj (m2 hv) (m2 hw) he),
      hf.diff.comp ((differentiable_const _).add differentiable_id).differentiableOn m1⟩
  have near : ∀ w ∈ closure (halfDisk R'), ‖w‖ < δ → f ((y : ℂ) + w) ∈ O := fun w hw hwδ =>
    hball ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hwδ, m2 hw⟩
  have key := h _ R' hch
    (fun y' hy' => ⟨near _ (N30_4Fin.real_mem_closure hy') (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_lt.2 hy').trans_le h1), y + y', by
        have k1 := abs_lt.1 hyR
        have k2 := abs_add_le y y'
        exact abs_lt.1 (by linarith [abs_lt.2 hy']), by rw [Complex.ofReal_add]⟩)
    (fun z hz => ⟨near z (subset_closure hz) ((N30_2Fin.mem_halfDisk.1 hz).2.trans_le h1), _, m1 hz, rfl⟩)
  have k3 := N30_4Fin.tendsto_add_real y (-y)
  rw [neg_add_cancel] at k3
  refine (key.comp k3).congr fun z => ?_
  show g (f ((y : ℂ) + (((-y : ℝ) : ℂ) + z))) = g (f z)
  rw [Complex.ofReal_neg, add_neg_cancel_left]

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem log_holo {A : Set ℂ} (hA : IsOpen A) {G f : ℂ → ℂ} (hG : ContinuousOn G A) (hf : DifferentiableOn ℂ f A)
    (he : ∀ y ∈ A, Complex.exp (G y) = f y) : DifferentiableOn ℂ G A := by
  intro y hy
  have h1 : DifferentiableAt ℂ f y := hf.differentiableAt (hA.mem_nhds hy)
  have h3 : HasStrictDerivAt Complex.exp (Complex.exp (G y)) (G y) := Complex.hasStrictDerivAt_exp _
  have h4 := h3.to_localInverse (Complex.exp_ne_zero _)
  have h5 : (h3.localInverse _ _ _ (Complex.exp_ne_zero _)) ∘ f =ᶠ[𝓝 y] G := by
    have h6 := h3.eventually_left_inverse (Complex.exp_ne_zero _)
    have h7 := (hG.continuousAt (hA.mem_nhds hy)).eventually h6
    filter_upwards [h7, hA.mem_nhds hy] with v hv hvA
    show h3.localInverse _ _ _ _ (f v) = _
    rw [← he v hvA]; exact hv
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm).differentiableWithinAt
  refine DifferentiableAt.comp y ?_ h1
  rw [← he y hy]
  exact h4.hasDerivAt.differentiableAt

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U} {a : OffRay} {K : Lbl → Set ℂ} {V : Lbl → ℂ → ℝ}
  {s r T : ℝ} {E : PlaneRay}

/-- The function `V₀`, given off `K₀`, has at the common banks of the part `K₁` and of each ray the values of the ray. -/
def Banked (U : Window) (w : ℂ) (K₁ K₀ : Set ℂ) (V₀ : ℂ → ℝ) (K : Lbl → Set ℂ) (V : Lbl → ℂ → ℝ) : Prop :=
  ∀ α : Lbl, α.good w U → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K₁ ∩ K α) →
    MapsTo f (halfDisk R) ((points U \ K₀) ∩ (points U \ K α)) →
      ∀ y ∈ Ioo (-R) R, Tendsto (fun x => V₀ (f x) - V α (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

/-- **The values across an arc.** -/
theorem offArc_of_reads {K₁ K₀ : Set ℂ} (hK₀ : IsClosed K₀) (h10 : K₁ ⊆ K₀) {M : Fld U} (hM : HarmonicDist M (points U \ K₀))
    (s₀ : Sample hk hG F φ w h K V) (c : ClearLine hk hG F φ w h a) (hb : Banked U w K₁ K₀ (hvalue M) K V)
    (hs : 0 ≤ s) (hsr : s < r) (hi : InjOn a.pos (Icc s r)) (hsub : a.pos '' Icc s r ⊆ K₁) (hE : E.canonicalTo T)
    (hbk : E.hasBanks (sd p.q) T) (hp : E.prefixTo T = (a.piece s r).map (translate (-a.pos s))) {N : ℤ}
    (H : LineReads hk hG F φ w h a K V s r E T N) {d : ℝ} (hd : d = N * period p.q - φ * (sd p.q).σ) :
    offArc p a s r E T d K₀ M := by
  intro f G R hR hfc hfi hfd hfm hGc hGe hGr ρ hρ
  have hf : N30_4Fin.Chart f R := ⟨hR, hfc, hfi, hfd⟩
  have hxc : Continuous a.pos := Complex.continuous_exp.comp c.arcy.1
  have along : Along E T (fun m => a.pos m + -a.pos s) s r :=
    ⟨hE.1, hsr, (hxc.add continuous_const).continuousOn, fun m hm n hn he => hi hm hn (add_right_cancel he),
      hp.trans (piece_moved hsr.le hxc.continuousOn (a.pos s))⟩
  have hout : ∀ z ∈ halfDisk R, f z - a.pos s ∈ E.outside T := fun z hz h1 => by
    have h2 : f z - a.pos s ∈ (fun m => a.pos m + -a.pos s) '' Icc s r := along.trace_eq ▸ h1
    obtain ⟨m, hm, he⟩ := h2
    have he' : a.pos m + -a.pos s = f z - a.pos s := he
    exact (hfm hz).2 (h10 (hsub ⟨m, hm, by linear_combination he'⟩))
  have hGd : DifferentiableOn ℂ G (halfDisk R) := log_holo (N30_2Fin.isOpen_halfDisk R) (hGc.mono subset_closure) hfd
    fun y hy => hGe y (subset_closure hy)
  have hval := N30_2Fin.HD.value (U.isOpen.sdiff hK₀) diff_subset hM
  refine N30_4Fin.odd_of_tendsto (R := R) (fun z hz => ?_) (fun y hy => ?_) hρ
  · have hn := (N30_2Fin.isOpen_halfDisk R).mem_nhds hz
    have ha : AnalyticAt ℂ f z := hfd.analyticAt hn
    have hg : AnalyticAt ℂ G z := hGd.analyticAt hn
    have a1 : InnerProductSpace.HarmonicAt (fun z => hvalue M (f z)) z := N4_1.harmonicAt_comp (hval.1 _ (hfm hz)) ha
    have a2 : InnerProductSpace.HarmonicAt (fun z => E.mean (sd p.q) T (f z - a.pos s)) z :=
      N4_1.harmonicAt_comp (f := fun z => f z - a.pos s) (hbk.1 _ (hout z hz)) (ha.sub analyticAt_const)
    have a3 : InnerProductSpace.HarmonicAt (fun z => p.A * (G z).im) z := hg.harmonicAt_im.const_smul (c := p.A)
    have a4 : InnerProductSpace.HarmonicAt (fun z => p.b * (G z).re) z := hg.harmonicAt_re.const_smul (c := p.b)
    exact a1.sub (((a2.add a3).add a4).add (InnerProductSpace.harmonicAt_const d))
  · obtain ⟨t, ht, he⟩ := hGr y hy
    have hfy : f (y : ℂ) = a.pos t := by
      rw [← hGe _ (N30_4Fin.real_mem_closure hy), he]; rfl
    obtain ⟨α, hα⟩ := c.sees t (hs.trans_lt ht.1)
    -- near the point the set of the ray is a part of the arc
    obtain ⟨e, he0, -, -, hK⟩ := (s₀.arc hα).short
    have hab : t ∈ Ioo (max (t - e) s) (min (t + e) r) :=
      ⟨max_lt (by linarith) ht.1, lt_min (by linarith) ht.2⟩
    have k1 := hK _ _ (le_max_left _ _) (min_le_left _ _) hab
    have k2 := arc_near hxc.continuousOn hi (le_max_right (t - e) s) (min_le_right (t + e) r) hab
    let O : Set ℂ := {z | (z ∈ K α ↔ z ∈ a.pos '' Icc (max (t - e) s) (min (t + e) r)) ∧
      (z ∈ a.pos '' Icc s r ↔ z ∈ a.pos '' Icc (max (t - e) s) (min (t + e) r))}
    have hO : O ∈ 𝓝 (f y) := hfy ▸ k1.and k2
    have hKO : ∀ z ∈ O, z ∈ K α → z ∈ K₀ := fun z hz h1 => h10 (hsub (hz.2.2 (hz.1.1 h1)))
    -- the mean and the function of the ray
    have L1 : Tendsto (fun z => hvalue M (f z) - V α (f z)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
      refine tendsto_chart (g := fun z => hvalue M z - V α z) hf hy hO fun f' R' hf' h1 h2 => ?_
      refine hb α hα.good f' R' hf' (fun y' hy' => ?_) (fun z hz => ?_) 0 ⟨neg_lt_zero.2 hf'.pos, hf'.pos⟩
      · obtain ⟨g1, x, hx, g2⟩ := h1 y' hy'
        obtain ⟨m, hm, g3⟩ := hGr x hx
        have g4 : f' (y' : ℂ) ∈ a.pos '' Icc s r := by
          rw [g2, ← hGe _ (N30_4Fin.real_mem_closure hx), g3]
          exact ⟨m, Ioo_subset_Icc_self hm, rfl⟩
        exact ⟨hsub g4, g1.1.2 (g1.2.1 g4)⟩
      · obtain ⟨g1, x, hx, g2⟩ := h2 z hz
        have g3 : f' z ∈ points U \ K₀ := g2 ▸ hfm hx
        exact ⟨g3, g3.1, fun g4 => g3.2 (hKO _ g1 g4)⟩
    -- the function of the ray and the mean of `E`
    have Tf : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[(K α)ᶜ] (Complex.exp (a.u t))) := by
      have g0 : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (Complex.exp (a.u t))) :=
        (show f (y : ℂ) = Complex.exp (a.u t) from hfy) ▸ hf.tendsto hy
      refine tendsto_nhdsWithin_iff.2 ⟨g0, ?_⟩
      filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy, (hf.tendsto hy).eventually hO] with z hz hzO h1
      exact (hfm hz).2 (hKO _ hzO h1)
    have L2 := (H t ht α hα).comp Tf
    have L3 : Tendsto G (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (a.u t)) := he ▸
      (hGc _ (N30_4Fin.real_mem_closure hy)).tendsto.mono_left
        ((nhdsWithin_le_iff.2 (N30_2Fin.halfDisk_mem_nhdsWithin hy)).trans (nhdsWithin_mono _ subset_closure))
    have L4 := ((Complex.continuous_im.tendsto _).comp L3).const_mul p.A
    have L5 := ((Complex.continuous_re.tendsto _).comp L3).const_mul p.b
    have key := ((L1.add L2).sub (L4.add L5)).sub_const d
    have e0 : 0 + lineVal p φ N (a.u t) - (p.A * (a.u t).im + p.b * (a.u t).re) - d = 0 := by
      rw [hd, ← N26_1Fin.flow_r p.q hk]
      show 0 + (N * (sd p.q).r + p.A * (a.u t).im + p.b * (a.u t).re - φ * (sd p.q).σ) - _ -
        (N * (sd p.q).r - φ * (sd p.q).σ) = 0
      ring
    rw [e0] at key
    refine key.congr fun z => ?_
    simp only [Function.comp_apply]
    show _ = hvalue M (f z) - (E.mean (sd p.q) T (f z - a.pos s) + p.A * (G z).im + p.b * (G z).re + d)
    ring

end IGBlueprint.PrintedP5
