import IGBlueprint.Lib.N29_13Fin
import IGBlueprint.Lib.N29_13FinSlf
import IGBlueprint.Lib.N30_1FinPlane
import IGBlueprint.Lib.PrintedP5PlaneGraph
import IGBlueprint.Lib.PrintedP5Cut

/-!
# IG IV, Theorem 1.7: a flow line, up to any time, in a good plane field

`Bgd b p`: the background `b` is proper and fits `p`, or it is the whole plane with the field modulo `2πχ`.

`ae_line`: almost surely the flow line exists; every disk away from `0` carries a good plane field, in which the ray
from the start of the line is of one of the two kinds `Mode`; and up to any time the line is a path `z` in the
logarithmic plane with the contact rule (`Rul`) and with finitely many self crossings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background} {u : ℂ} {v φ : ℝ} {w : ℂ}

/-- The two kinds of backgrounds of the printed theorem. -/
def Bgd (b : Background) (p : Seed) : Prop := b.fits p ∨ b = Background.plane (period p.q)

/-- In every window with compact closure the whole-plane field modulo `2πχ` is a good conic field. -/
theorem planeP_carry (hp : p.good) (hk : flowing p.q) {Q : PlaneField → Prop} (hQ : ∀ᵐ H ∂plaw p, Q H) :
    ∀ᵐ h ∂(Background.plane (period p.q)).law, ∀ c, (points (cw c)).Nonempty →
      ∃ H, Q H ∧ fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H) := by
  refine ae_all_iff.2 fun c => ?_
  by_cases hne : (points (cw c)).Nonempty
  swap
  · exact ae_of_all _ fun _ h => absurd h hne
  obtain ⟨ρ, hρ, hsub⟩ := (compact_cw c).isBounded.subset_ball_lt 0 0
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := 0) hρ
  set W := ballWin 0 ρ with hW
  have hin : insideCompactly (cw c) W := ⟨compact_cw c, by rw [hW, points_ball]; exact hsub⟩
  have hle : cw c ≤ W := subset_closure.trans hin.2
  have hb : (Background.proper W (0 : ℂ → ℝ)).fits p :=
    ⟨Or.inl ⟨g1, g2, fun _ _ => InnerProductSpace.harmonicAt_const 0, rfl⟩, g3, fun h => absurd h g2⟩
  have hl : (Background.proper W (0 : ℂ → ℝ)).law = gffLaw W 0 := ite_eq_right g2
  let q : Fld (cw c) → Prop := fun f => ∃ H, Q H ∧ fieldCongr p.r f (restrictField (cw c) H)
  have h1 : ∀ᵐ f ∂gffLaw W 0, q (restrictField (cw c) f) := by
    have := ae_carry_fld hp hb hQ
    rw [hl] at this
    exact this.mono fun f hf => hf c hne hin
  have hs1 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs2 : StandardBorelSpace (Fld (cw c)) := LQGMetric.standardBorelSpace_distOn _
  have hprob : IsProbabilityMeasure (gffLaw W 0) := N25_2.isProbabilityMeasure_gffLaw g1.2
    (continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet)
  have h2 := ae_map_of_ae (N25_2.measurable_restrictField hle) h1
  have h3 : (Background.plane (period p.q)).law.map (restrictField (cw c)) ≪
      (gffLaw W 0).map (restrictField (cw c)) := by
    rw [planeP_law hk]
    exact plane_ac (N21_2.seed_r_pos (good hk)) g1 hne hin.1 hin.2
  have h4 := h3.ae_le h2
  exact (ae_of_ae_map (N25_2.measurable_restrictField le_top).aemeasurable h4).mono fun h hh _ => hh

namespace Bgd

theorem isProb (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) : IsProbabilityMeasure b.law := by
  rcases hb with hb | rfl
  · exact isProb_bg hp hb
  · exact isProb_planeP hk

/-- The line exists. -/
theorem offGraph (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (v : ℝ) (hu : Complex.exp u ∈ points b.U) :
    OffGraph b p u v (offGraph b p u v) := by
  rcases hb with hb | rfl
  · exact part_one frozen27_3 frozen27_5 N28_2Proof.n28_2 hp hk.2 hb v hu
  · exact offGraph_planeP p u v hp hk.2

/-- Every disk away from `0` carries a good plane field. -/
theorem lift (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ g ∂plaw (sd p.q), Q g) :
    ∀ᵐ h ∂b.law, ∀ L : Lab, L.ok b.U → ∃ g, Q g ∧ Fits p.q p h L g := by
  rcases hb with hb | rfl
  · exact ae_lift hk hp hb hQ
  · exact planeP_lift hk hQ

/-- Every window with compact closure carries a good conic field. -/
theorem carry (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ H ∂plaw p, Q H) : ∀ᵐ h ∂b.law, ∀ c, (points (cw c)).Nonempty →
      insideCompactly (cw c) b.U → ∃ H, Q H ∧
        fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H) := by
  rcases hb with hb | rfl
  · exact ae_carry_fld hp hb hQ
  · exact (planeP_carry hp hk hQ).mono fun h hh c h1 _ => hh c h1

end Bgd

/-- **The path of a good conic field has the contact rule and finitely many self crossings.** -/
theorem ae_rul (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (φ : ℝ) (hw : w ≠ 0) : ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Complex.exp u₀ = w →
      Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
        Rul p.q u₀ z ∧ {q : ℝ × ℝ | XP (ex z) (ex z) q.1 q.2}.Finite := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good frozen27_5 h28 hp hk.2
  choose S hS using fun α => exists_smp hp hk.2 hΦ α
  have h0 : ∀ᵐ H ∂plaw p, ∀ j i : ℤ, ∀ L : Lab, L.ok ⊤ → ∃ g,
      Two hk hG F (φ + j * p.r / p.σ) (N37_1Fin.angUp p (φ + j * p.r / p.σ) i) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      ae_lift hk hp (fits_conic hp) (ae_two frozen27_3 frozen27_5 h28 hk hG hF _ _ w)
  filter_upwards [h0, lineStep hk hG φ hw hp hF hΦ hS, selfStep hk hG φ w hp hF hΦ hS,
    loopStep hk hG φ w hp hF hS, unbStep hk hG φ w hp hF] with H h0 ⟨b1, b2, b3⟩ b4 b5 b6 j u₀ z hu hz
  refine ⟨⟨hz.cont, hz.bot, fun s => (hz.fl s).locArc, hz.nolim, fun i =>
      ⟨((φ + j * p.r / p.σ) - N37_1Fin.angUp p (φ + j * p.r / p.σ) i) * chi p.q, fun s r hsr => ?_⟩⟩,
    finite_xp (l := pl p S H) (period_pos' hk) ⟨b1, fun _ _ => hts_dense p, hz.cont, hz.bot,
      fun s => (hz.fl s).locArc, b2 j u₀ z hz, b3 u₀ hu, (b4 j u₀ z hz).1, (b4 j u₀ z hz).2, b5 j u₀ z hz,
      b6 j u₀ z hz⟩⟩
  have h3 := con_of_fl (h0 j i) (hz.fl s) (Fl.deck (hz.fl r) i) hsr
  rwa [ex_deck] at h3

/-- A plane field in which the ray from the start is of one of the two kinds. -/
def Gst (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (g : PlaneField) : Prop :=
  (Gd hk hG F φ w g ∧ Gr F φ w g) ∧ N30_1Fin.Mode (sd p.q) (ray F φ w g)

theorem ae_gst (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂plaw (sd p.q), Gst hk hG F φ w g :=
  ((ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w).and (ae_gr hk hG hF φ w)).and
    (N30_1Fin.ae_rp (good hk) hF w φ (N30_1Fin.ae_mode (good hk) hk.2))

/-- **The line up to any time.** -/
theorem ae_line (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (hv : φ * (sd p.q).σ = v) (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, (offGraph b p u v h).continuation p u v h ∧
      (∀ L : Lab, L.ok b.U → ∃ g, Gst hk hG F φ (Complex.exp u) g ∧ Fits p.q p h L g) ∧
      ∀ T > 0, ∃ z, Rul p.q u z ∧ {q : ℝ × ℝ | XP (ex z) (ex z) q.1 q.2}.Finite ∧
        ∀ s, Real.exp s ≤ T → z s = (offGraph b p u v h).u (Real.exp s) := by
  have hQ := (ae_rul hp hk hG hF φ (Complex.exp_ne_zero u)).and (ae_all_iff.2 fun j : ℤ =>
    ae_gh frozen27_3 frozen27_5 N28_2Proof.n28_2 hp hk (fits_conic hp) hG hF (φ + j * p.r / p.σ) (Complex.exp u))
  filter_upwards [(hb.offGraph hp hk v hu).2, hb.lift hp hk (ae_gst hk hG hF φ (Complex.exp u)),
    hb.carry hp hk hQ] with h h2 h3 h4
  replace h2 := h2.1
  refine ⟨h2, h3, fun T hT0 => ?_⟩
  set a := offGraph b p u v h with ha
  have hc : Continuous a.u := h2.1.1
  have h0 : ∀ t ≤ 0, a.u t = u := h2.1.2.1
  have hU : range a.pos ⊆ points b.U := h2.1.2.2.1.trans sdiff_subset
  have hh : Gh hk hG F φ (Complex.exp u) h := fun L hL => (h3 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩
  have hfl : ∀ t > 0, Fl hk hG F φ (Complex.exp u) p h a.u t := fun t ht => fl_of_cont hv hh h2 ht
  have hpc : Continuous a.pos := Complex.continuous_exp.comp hc
  obtain ⟨c, c1, -, c3⟩ := window_of b.U.isOpen (K := a.pos '' Icc 0 T) (isCompact_Icc.image hpc)
    ((isConnected_Icc hT0.le).image _ hpc.continuousOn) ((image_subset_range _ _).trans hU)
  obtain ⟨H, ⟨hQH, hGh⟩, i, hi⟩ := h4 c ⟨_, c1 ⟨0, ⟨le_rfl, hT0.le⟩, rfl⟩⟩ c3
  obtain ⟨z, hz, hzv⟩ := exists_run (T := T) (hGh (-i)) hc h0 (fun t ht =>
    (hfl t ht.1).transfer (subset_closure.trans c3.2) hi (c1 ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)) hT0
  obtain ⟨h5, h6⟩ := hQH (-i) u z rfl hz
  exact ⟨z, h5, h6, hzv⟩

end IGBlueprint.PrintedP5
