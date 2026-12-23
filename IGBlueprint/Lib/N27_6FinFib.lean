import IGBlueprint.Lib.N27_6FinPln
import IGBlueprint.Lib.N27_6FinFid
import IGBlueprint.Lib.N27_6FinKer
import IGBlueprint.Lib.N27_6FinFol
import IGBlueprint.Lib.N25_6LandTl
import IGBlueprint.Lib.N25_6LandTra
import IGBlueprint.Lib.N43_2FinLate

/-!
# Node 27.6: no landing with a gap outside the range, given the past

`fibre_off`: let `C` be a corridor from the tip of the ray at time `s` to the wall. If the boundary value at the wall is the
one of a word whose weight is outside `(crit, avoid)`, then, given the ray up to `s`, almost surely the rest of the ray does
not run in the corridor to a point near the end of the corridor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N25_6Land IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N27_3Fin (Tip)
open IGBlueprint.Lib.N27_5Fin (tmG)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {K : Set ℂ} {o : Opening} {W : WallCollar} {x : ℝ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- The tip of the inward ray, read in the chart. -/
theorem tip_read (C : Tip K o G k₀ δ) {ζ u : ℂ} (h1 : ‖ζ‖ ≤ 1) (h2 : ζ ≠ 0) (hu : u ∈ H)
    (h : F K ζ = phys K o (G u)) : ζ = o.f (hat G k₀ u) := by
  rw [hat_up hu]
  have h3 : ‖ζ‖ < 1 := lt_of_le_of_ne h1 fun h4 =>
    Hull.ext_disjoint (C.phys_ext hu) (h ▸ C.hull.F_circle h4)
  exact C.hull.F_inj (mem_punc.2 ⟨h3, h2⟩) (C.punc_mem hu) h

/-- **The statement in one region.** -/
theorem fibre_region {p : Seed} (hp : p.good) (hq : p.q < 4) {U : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hW : W.good p U m) {κ : Measure (MaxPair U)} {n₀ : ℕ} {s : ℝ} {e : PlaneRay} (R : RLawG p U m κ n₀ s e)
    (hoa : o.a = e.lifted p.ρ s) (hv : o.valid) (hunf : o.unforced) {c : ℝ} (hc : 0 < c) (hclear : Clear o.word c)
    (C : CorW (e.trace s) o W x A G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {a : ℂ → ℝ} {n₁ n₂ : ℤ}
    (ha : ∀ t ∈ Ioo (1 - δ) (1 + δ), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (h1 : ∀ u ∈ H, aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ u = W.arg (rW (e.trace s) o G W u) + a u + n₁ * fullTurn)
    (h2 : ∀ u ∈ H, phiL (e.trace s) ℓ₁ u = ((Real.log ‖phys (e.trace s) o (G u)‖ : ℝ) : ℂ) +
      (W.branch (rW (e.trace s) o G W u) : ℝ) * Complex.I + n₂ * (2 * π * Complex.I))
    {b ρ : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hρ : lam p.q * (1 + ρ) = W.value - fullTurn * (chi p.q * n₁ + p.A * n₂))
    (hout : ρ ∉ Ioo (crit p.q) (avoid p.q)) :
    ∃ r₀ > 0, b + r₀ ≤ 1 ∧ ∀ Ω r, Obs Ω r → 0 < r → r < r₀ → ∀ᵐ y ∂κ, ∀ v : ℝ → ℂ,
      ContinuousOn v (Alive U y.1 ∩ Ici s) → v s = 0 →
      (∀ t ∈ Alive U y.1, s < t → v t ∈ Ω ∧ phys (e.trace s) o (G (v t)) = posAt U y.1 t) →
      ∀ x' : ℝ, b < x' → ¬ Tendsto v (late (Alive U y.1)) (𝓝 (x' : ℂ)) := by
  have hk : flowing p.q := ⟨hp.1, hq⟩
  obtain ⟨T, hsT, hg⟩ := R.geo
  have hprob := R.prob
  have hrdy : o.word.ready := hclear.ready (N24_1Fin.word_ordered o C.tip.hz hv.2.2.2.1 hv.1.1) hc
  have how : o.a.w = -e.U s := by rw [hoa]; rfl
  have hopen : IsOpen (points U \ e.trace s) := U.isOpen.sdiff (hull_trace hg hsT).comp.isClosed
  let V : Window := ⟨points U \ e.trace s, hopen⟩
  have hV : points V = points U \ e.trace s := rfl
  have hVU : V ≤ U := sdiff_subset
  -- the mean
  obtain ⟨M, hM, hlaw⟩ := R.field
  obtain ⟨g, hgh, hgM, hgb⟩ := exists_mean_chart hg hsT hU.1.2 R.sub hU.2.2.2.2 hM
  have hgl : κ.map (fun y => restrictField V y.2) = gffLaw V g :=
    hlaw V g hV ((hgh.continuousOn).locallyIntegrableOn hopen.measurableSet) hgM
  have hδ := C.tip.chart.pos
  have hg0 : ∀ t ∈ Ioo (-δ) δ, Tendsto (fun u => g (phys (e.trace s) o (G u)) -
      e.extMean p s (phys (e.trace s) o (G u))) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    obtain ⟨ε, hε, hl⟩ := C.loc hW.1 (Or.inl ht)
    exact (hgb hl).1 (tip_tendsto C.tip ht) fun u hu => C.tip.phys_ext hu.1
  have hg1 : ∀ t ∈ Ioo (1 - δ) (1 + δ), Tendsto (fun u => g (phys (e.trace s) o (G u)) -
      m (phys (e.trace s) o (G u))) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    obtain ⟨ε, hε, hl⟩ := C.loc hW.1 (Or.inr ht)
    exact (hgb hl).2 fun M hM hMc => C.leaves hW.1 ht hM hMc
  obtain ⟨r₁, hr₁, -, hr₁b, hr₁1, hcomp⟩ := corridor_field hg hsT hU.1.2 hp hW C L how R.X ha h1 h2 hV
    (by rw [hV]; exact hgh) hg0 hg1 hb hb1 hρ
  have hinv : ∀ ζ, localCoord (e.inv s) ζ = F (e.trace s) ζ := fun ζ => by
    show N21_3.chart (e.inv s) _ = N21_3.chart (mapOf (e.trace s)) _
    rw [mapOf_trace hg hsT]
  obtain ⟨r₂, hr₂, hplan⟩ := exists_planW C.tip L hU R.sub ((C.maps hW.1).mono_right sdiff_subset) hinv hv hc hclear
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, by linarith [min_le_left r₁ r₂], fun Ω r hΩ hr hrr => ?_⟩
  have hrr1 := hrr.trans_le (min_le_left _ _)
  have hrr2 := hrr.trans_le (min_le_right _ _)
  obtain ⟨G₂, k₂, δ₂, dd, hb₂, Rg', hus, hval, hmat, hmaps⟩ := hplan Ω r hΩ hr hrr2 b ρ (by linarith)
  -- the windows of the caps
  choose ι₀ hι₀ using hmaps
  let ι : ℕ → ℕ := fun n => max n₀ (ι₀ n)
  have hmono := N22_1Fin.exhausts_mono (exh_proper hU)
  have hι : ∀ n, MapsTo (localCoord (e.inv s) ∘ o.f)
      (closure (points (nst G k₀ G₂ k₂ dd n).outer.inside)) (points (exhauster U (ι n))) := fun n p hp =>
    hmono (le_max_right _ _) (hι₀ n hp)
  -- the field along the corridor
  let Ob : Window := win Ω
  have hOb : points Ob = Ω := hΩ.pts
  have hObH : points Ob ⊆ H := by rw [hOb]; exact hΩ.sub
  have hd1 : DifferentiableOn ℂ (fun u => phys (e.trace s) o (G u)) (points Ob) := C.tip.phys_diff.mono hObH
  have hi1 : InjOn (fun u => phys (e.trace s) o (G u)) (points Ob) := C.tip.phys_inj.mono hObH
  have hmV : MapsTo (fun u => phys (e.trace s) o (G u)) (points Ob) (points V) := fun u hu => C.maps hW.1 (hObH hu)
  have hm1 : MapsTo (fun u => phys (e.trace s) o (G u)) (points Ob) (points U) := hmV.mono_right hVU
  have hac : ContinuousOn (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) (points Ob) := (harmonic_tmG C.tip L p).continuousOn.mono hObH
  let X : MaxPair U → Fld Ob := fun y =>
    pullAdd Ob (fun u => phys (e.trace s) o (G u)) (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) y.2
  have hXm : Measurable X := (N25_6Fin.measurable_pull hd1 hi1 hm1 hac).comp measurable_snd
  have hXe : ∀ y, X y = pullAdd Ob (fun u => phys (e.trace s) o (G u)) (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃)
      (restrictField V y.2) := fun y => (N25_6Fin.pullAdd_restr hd1 hi1 hmV hVU hac y.2).symm
  have hXl : κ.map X = (gffLaw V g).map (pullAdd Ob (fun u => phys (e.trace s) o (G u))
      (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃)) := by
    rw [← hgl]
    refine (congrArg (fun f => κ.map f) (funext hXe)).trans ?_
    exact (Measure.map_map (N25_6Fin.measurable_pull hd1 hi1 hmV hac)
      ((N2_3R.measurable_restrictField hVU).comp measurable_snd)).symm
  have hG₂k : ∀ (a b : ℝ), G₂ '' kcap a b ⊆ points Ob := fun a b => by
    rw [hOb, ← hb₂.image_eq]; exact image_mono fun v hv => hv.1
  have hdd := Rg'.d0
  -- the chord
  have hZ : ∀ᵐ c ∂chordal p.q (Word.one .right b ρ), c ∈ {c : Curve | ((c.Simple ∧ c.start = pt 0 ∧
      c.trace ⊆ closure half) ∧ Off .right b c) ∧ (c.run 1 = pole ∨ c.run 1 = realPt b)} := by
    have a1 := ae_off hk hb hout .right
    have e1 : markW .right b ρ = Word.one .right b ρ := by simp [markW, Side.sign]
    rw [e1] at a1
    exact a1.and (ae_end hk hb hout)
  have key := companion_chord hp.1 (B := lch (Word.one .right b ρ) G k₀ δ ℓ₃) (N := nst G k₀ G₂ k₂ dd) (Ob := Ob) hObH
    (fun n => (hus n).2.1) hval (fun n q hq => ?_) (κ := κ) (X := X) hXm.aemeasurable
    (E := fun n x => o.toEdge (nst G k₀ G₂ k₂ dd n) ((x.1 (ι n)).inward s)) (fun n => ?_)
    (by rw [hXl]; exact (hcomp Ω r hΩ hr hrr1).1) hZ
  · filter_upwards [key, R.fine] with y ⟨c, ⟨⟨⟨c1, c2, c3⟩, c4⟩, c5⟩, hseg⟩ hf v hvc hv0 hvH x' hx' hlim
    have hw := hf.1.walks
    have htr : (y.1 n₀).trace s = e.trace s := by
      have h2 : ((y.1 n₀).absolute s).trace s = (e.absolute s).trace s := by rw [hf.2.1]
      rwa [trace_absolute, trace_absolute] at h2
    have hUs : (y.1 n₀).U s = e.U s := by
      have h2 : ((y.1 n₀).absolute s).U s = (e.absolute s).U s := by rw [hf.2.1]
      change (y.1 n₀).U (min s s) = e.U (min s s) at h2
      rwa [min_self] at h2
    have hinv' : (y.1 n₀).inv s = e.inv s := by unfold PlaneRay.inv; rw [htr]
    have hsA : s ∈ Alive U y.1 := ⟨n₀, hf.2.2.le⟩
    have hAo := isOpen_alive hw
    obtain ⟨P, hP⟩ := exists_tail hw C.tip htr (by rw [hUs]; exact how) hf.2.2 (N := nst G k₀ G₂ k₂ dd) (ι := ι)
      (fun n => le_max_left _ _) (by rw [hinv']; exact hι)
    set J : Set ℝ := {t | 0 ≤ t ∧ s + t ∈ Alive U y.1} with hJ
    have hlate : (late (Alive U y.1)).NeBot := N43_2Fin.neBot_late ⟨s, hsA⟩ hAo
    have hbs : ∀ n, s + ((Ray.endTime U y.1 (ι n) - s).toNNReal : ℝ) = Ray.endTime U y.1 (ι n) := fun n => by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (hf.2.2.le.trans (hw.past (le_max_left _ _)).1))]; ring
    have hb₂' : G₂ '' H = Ω := hb₂.image_eq
    have hbΩ : (b : ℂ) ∉ closure Ω := fun h => by
      rcases hΩ.real b h with h3 | h3
      · have := (abs_le.1 h3).2; linarith
      · have := (abs_le.1 h3).1; linarith
    have hres := follow (u := fun t => v (s + t)) (l := map (fun t => t - s) (late (Alive U y.1))) (y := (x' : ℂ))
      Rg' L (one_ready hb) P c1 c2 (fun t ht => c3 ⟨t, ht, rfl⟩)
      (by rw [hb₂']; exact exists_out' c1 c2 c5 hΩ.bdd.closure hbΩ)
      (fun n => (hseg n).symm) (J := J) (fun t ht t' ht' => ⟨ht'.1, low_alive ht.2 (mem_Iic.2 (by linarith [ht'.2]))⟩)
      (fun t ht => ht.1) (fun n => ⟨NNReal.coe_nonneg _, by rw [hbs]; exact N25_6Fin.endTime_alive _⟩)
      (hvc.comp (by fun_prop) fun t ht => ⟨ht.2, mem_Ici.2 (by linarith [ht.1])⟩) (by simpa using hv0)
      (fun t ht ht0 => by rw [hb₂']; exact (hvH _ ht.2 (by linarith)).1) (fun n t ht => ?_) ?_
      (by
        rw [tendsto_map'_iff]
        refine hlim.congr fun t => ?_
        simp)
    · exact c4 x' (by simpa [Side.sign] using hx') hres
    · have hle : s + (t : ℝ) ≤ Ray.endTime U y.1 (ι n) := by
        rw [← hbs n]; have : (t : ℝ) ≤ _ := NNReal.coe_le_coe.2 ht; linarith
      rcases eq_or_lt_of_le t.2 with h3 | h3
      · have h4 : t = 0 := NNReal.coe_eq_zero.1 h3.symm
        rw [h4, P.zero n]
        simp only [NNReal.coe_zero, add_zero]
        rw [hv0, C.tip.chart.hat_zero, N24_1Fin.f_zero C.tip.hz]
      · have h3' : (0 : ℝ) < t := h3
        obtain ⟨i1, i2, i3⟩ := inward_tip_spec (hw.geo (ι n)) hle
        obtain ⟨j1, j2⟩ := hvH (s + t) (low_alive (N25_6Fin.endTime_alive (ι n)) (mem_Iic.2 hle)) (by linarith)
        refine tip_read C.tip i1 i2 (hΩ.sub j1) ?_
        rw [hP n t ht, j2, (hw.read hle).2]
    · rw [eventually_map]
      filter_upwards [N25_6Fin.late_mem hsA] with t ht
      exact ⟨by linarith [mem_Ioi.1 ht.2], by simpa using ht.1⟩
  · obtain ⟨v, hv1, h1, rfl⟩ := outer_points C.tip Rg'.h₂ Rg'.hm (by positivity) hdd Rg'.dδ
      (N4_1.middle_subset_outer (hus n).2.1 hq)
    show back G k₀ δ _ ∈ _
    rw [C.tip.chart.back_hat (Or.inl h1)]
    exact hG₂k _ _ ⟨v, hv1, rfl⟩
  · obtain ⟨heq, Gn, hGm, hGe, -, hGb⟩ := R.tests (ι n) (le_max_left _ _) o (nst G k₀ G₂ k₂ dd n) hoa (hus n) hrdy hunf (hι n)
    refine ⟨Gn, hGm, ?_, hGb _ (hval n) (hmat n p.q)⟩
    have hmeas : AEMeasurable (fun x : MaxPair U => o.fromExit (nst G k₀ G₂ k₂ dd n) p s (x.1 (ι n), x.2)) κ := by
      by_contra hcon
      simp only [Measure.map_of_not_aemeasurable_of_ne_zero hcon (IsProbabilityMeasure.ne_zero κ)] at heq
      exact experiment_no_atom hp.1 (hus n).2.1 hrdy _ heq.2
    have h1 := ae_of_ae_map hmeas hGe
    filter_upwards [h1, R.fine] with x hx hf
    refine hx.symm.trans (congrArg Gn ?_)
    obtain ⟨T', hT', hg'⟩ : ∃ T', s ≤ T' ∧ (x.1 (ι n)).geometricTo T' :=
      ⟨_, hf.2.2.le.trans (hf.1.walks.past (le_max_left _ _)).1, hf.1.walks.geo (ι n)⟩
    have htr0 : (x.1 n₀).trace s = e.trace s := by
      have h2 : ((x.1 n₀).absolute s).trace s = (e.absolute s).trace s := by rw [hf.2.1]
      rwa [trace_absolute, trace_absolute] at h2
    have htr : (x.1 (ι n)).trace s = e.trace s := by
      rw [← N25_6Land.trace_past hf.1.walks (le_max_left n₀ (ι₀ n)) hf.2.2.le, htr0]
    have hoa' : o.a = (x.1 (ι n)).lifted p.ρ s := by
      have h3 : (x.1 (ι n)).absolute s = e.absolute s := by
        rw [← hf.2.1]; exact (past_absolute hf.1.walks (le_max_left n₀ (ι₀ n)) hf.2.2.le).symm
      have hlif : ∀ e' : PlaneRay, (e'.absolute s).lifted p.ρ s = e'.lifted p.ρ s := fun e' => by
        show CircleWord.reciprocal (-e'.U (min s s)) (-(e'.U (min s s) + e'.X (min s s))) _ = _
        rw [min_self]; rfl
      rw [hoa, ← hlif, ← h3, hlif]
    exact field_id C.tip L Rg'.h₂ Rg'.hm (a := (n : ℝ) + 1) (by positivity) hdd Rg'.dδ hg' hT' htr
      hp hoa' (Word.one .right b ρ) hObH hd1 hi1 hm1 (hG₂k _ _) x.2

end IGBlueprint.Lib.N27_6Fin
